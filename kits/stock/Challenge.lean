import Blanc.Lift.Stock.Blocked

/-!
# Stock token: supply accounting

The statements of the Stock kit, about the deployed runtime of Robinhood's stock token implementation
`0xb35490d6f9163DE4F80d88dc75c3516eb64C5aE2` on Robinhood Chain (chain 4663), certified as
`Blanc.Lift.Stock.code` by the model this kit pins. A task names one theorem of this file.

Every theorem is about one execution frame `F` running those bytes from pc 0 with an empty stack
and empty memory, on a fork Blanc covers, that finishes normally in `post`, with gas below `2 ^ 256`.
These are the premises of the role, pause and blocklist theorems in `usebrainchain/stock-token-proofs`.
The storage is that of the account the frame runs for, `F.sevm.currentTarget`: the token proxy, when
the proxy enters the implementation with `DELEGATECALL`. Nothing is assumed about the caller, the
calldata past the selector, the storage, the rest of the world or the registry's code.

Storage words are 256-bit and wrap, as the EVM's do. The balances and the supply live in
OpenZeppelin's ERC-7201 slot for `ERC20Storage`, `0x52c6…ce00`: the balances mapping at offset 0,
the allowances at 1 and `totalSupply` at 2. A mapping entry's slot is the Keccak-256 hash of the
key and the mapping's slot, as Solidity computes it. Lean cannot rule out that such a hash equals
the `totalSupply` slot, so each theorem assumes it for the entries the call can write: without a
Keccak-256 collision, the premise holds.

`pause_requires_role` is the reference: the model already proves it, and the check runs its
pinned solution after a timeout to tell a slow proof from a slow machine.
-/

namespace BrainChainKit.Stock

open Jaune Blanc Blanc.Lift

/-- `ERC20Storage` of OpenZeppelin's upgradeable ERC-20, at its ERC-7201 location; the balances mapping. -/
def erc20Slot : B256 := 0x52c63247e1f47db19d5ce0460030c497f067ca4cebf71ba98eeadabe20bace00

/-- The allowances mapping, at offset 1. -/
def allowancesSlot : B256 := 0x52c63247e1f47db19d5ce0460030c497f067ca4cebf71ba98eeadabe20bace01

/-- `totalSupply`, at offset 2. -/
def totalSupplySlot : B256 := 0x52c63247e1f47db19d5ce0460030c497f067ca4cebf71ba98eeadabe20bace02

/-- `NoncesStorage` (permit nonces), at its ERC-7201 location. -/
def noncesSlot : B256 := 0x5ab42ced628888259c08ac98db1eb0cf702fc1501344311d8b100cd1bfe4bb00

/-- The slot of `balanceOf(a)`: `keccak256(abi.encode(a, erc20Slot))`. -/
def balanceSlot (a : Adr) : B256 := Bytes.keccak (a.toB256.toBytes ++ erc20Slot.toBytes)

/-- The slot of `allowance(owner, spender)`. -/
def allowanceSlot (owner spender : Adr) : B256 :=
  Bytes.keccak (spender.toB256.toBytes ++ (Bytes.keccak (owner.toB256.toBytes ++ allowancesSlot.toBytes)).toBytes)

/-- The slot of `nonces(a)`. -/
def nonceSlot (a : Adr) : B256 := Bytes.keccak (a.toB256.toBytes ++ noncesSlot.toBytes)

/-- The storage of the account the frame runs for, when the frame starts. -/
def storageBefore (F : Exec.Deriv) : Stor := F.devm.state.getStor F.sevm.currentTarget

/-- The same account's storage when the frame finishes in `post`. -/
def storageAfter (F : Exec.Deriv) (post : Devm) : Stor := post.state.getStor F.sevm.currentTarget

/-- What a successful `mint(to, amount)` did: `to` is not the zero address, the supply did not
overflow, the supply and `to`'s balance each grew by `amount`, and no other slot changed. -/
def Minted (F : Exec.Deriv) (post : Devm) : Prop :=
  let recipient := Blanc.Lift.Stock.argAdr F.sevm 0
  let amount := Sevm.argWord F.sevm 1
  recipient.toB256 ≠ 0 ∧
  ((storageBefore F).get totalSupplySlot).toNat + amount.toNat < 2 ^ 256 ∧
  (storageAfter F post).get totalSupplySlot = (storageBefore F).get totalSupplySlot + amount ∧
  (storageAfter F post).get (balanceSlot recipient) = (storageBefore F).get (balanceSlot recipient) + amount ∧
  ∀ k, k ≠ totalSupplySlot → k ≠ balanceSlot recipient → (storageAfter F post).get k = (storageBefore F).get k

/-- What a successful `burn(from, amount)` or `adminBurn(from, amount)` did: `from` is not the zero
address and held at least `amount`, the supply and `from`'s balance each fell by `amount`, and no
other slot changed. -/
def Burned (F : Exec.Deriv) (post : Devm) : Prop :=
  let source := Blanc.Lift.Stock.argAdr F.sevm 0
  let amount := Sevm.argWord F.sevm 1
  source.toB256 ≠ 0 ∧
  amount.toNat ≤ ((storageBefore F).get (balanceSlot source)).toNat ∧
  (storageAfter F post).get totalSupplySlot = (storageBefore F).get totalSupplySlot - amount ∧
  (storageAfter F post).get (balanceSlot source) = (storageBefore F).get (balanceSlot source) - amount ∧
  ∀ k, k ≠ totalSupplySlot → k ≠ balanceSlot source → (storageAfter F post).get k = (storageBefore F).get k

/-- The addresses a call names: the caller and the first two arguments read as addresses. Every
mapping entry an entry point other than `mint`, `burn` and `adminBurn` writes is keyed by these. -/
def namedAddrs (F : Exec.Deriv) : List Adr :=
  [F.sevm.caller, Blanc.Lift.Stock.argAdr F.sevm 0, Blanc.Lift.Stock.argAdr F.sevm 1]

/-- No balance, allowance or nonce entry keyed by the addresses the call names sits at the
`totalSupply` slot. -/
def SupplySlotApart (F : Exec.Deriv) : Prop :=
  ∀ a ∈ namedAddrs F, balanceSlot a ≠ totalSupplySlot ∧ nonceSlot a ≠ totalSupplySlot ∧
    ∀ b ∈ namedAddrs F, allowanceSlot a b ≠ totalSupplySlot

/-- **Mint.** A successful `mint(to, amount)` adds exactly `amount` to the supply and to `to`'s
balance and writes nothing else. -/
theorem supply_mint {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = Blanc.Lift.Stock.code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = Blanc.Lift.Stock.mintSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork)
    (gas : F.devm.gasMeasure < 2 ^ 256)
    (apart : balanceSlot (Blanc.Lift.Stock.argAdr F.sevm 0) ≠ totalSupplySlot) :
    Minted F post := sorry

/-- **Burn.** A successful `burn(from, amount)` removes exactly `amount` from the supply and from
`from`'s balance and writes nothing else. -/
theorem supply_burn {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = Blanc.Lift.Stock.code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = Blanc.Lift.Stock.burnSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork)
    (gas : F.devm.gasMeasure < 2 ^ 256)
    (apart : balanceSlot (Blanc.Lift.Stock.argAdr F.sevm 0) ≠ totalSupplySlot) :
    Burned F post := sorry

/-- **Admin burn.** The same for `adminBurn(from, amount)`. -/
theorem supply_adminBurn {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = Blanc.Lift.Stock.code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = Blanc.Lift.Stock.adminBurnSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork)
    (gas : F.devm.gasMeasure < 2 ^ 256)
    (apart : balanceSlot (Blanc.Lift.Stock.argAdr F.sevm 0) ≠ totalSupplySlot) :
    Burned F post := sorry

/-- **Everything else.** A successful call of any other entry point, the fallback included,
leaves the supply as it was. -/
theorem supply_kept {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = Blanc.Lift.Stock.code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm ∉
      [Blanc.Lift.Stock.mintSelector, Blanc.Lift.Stock.burnSelector, Blanc.Lift.Stock.adminBurnSelector])
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork)
    (gas : F.devm.gasMeasure < 2 ^ 256)
    (apart : SupplySlotApart F) :
    (storageAfter F post).get totalSupplySlot = (storageBefore F).get totalSupplySlot := sorry

/-- **The supply property**: the four theorems above together. -/
theorem supply :
    type_of% @supply_mint ∧ type_of% @supply_burn ∧ type_of% @supply_adminBurn ∧
      type_of% @supply_kept := sorry

/-- **Reference.** `pause()` succeeds only when the registry answers `hasRole(TOKEN_PAUSER_ROLE,
caller)` with 1; `Blanc.Lift.Stock.pause_requires_role` in the model, restated. -/
theorem pause_requires_role {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = Blanc.Lift.Stock.code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = Blanc.Lift.Stock.pauseSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    ∃ out : Bytes,
      StaticAnswered F.sevm F.devm Blanc.Lift.Stock.registry
        (Blanc.Lift.Stock.hasRoleData Blanc.Lift.Stock.tokenPauserRole F.sevm.caller) out ∧
      32 ≤ out.length ∧ Bytes.toB256 (out.take 32) = 1 := sorry

end BrainChainKit.Stock
