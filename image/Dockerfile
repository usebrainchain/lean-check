# The Lean checker for one formal-conjectures commit: Lean, Mathlib and every upstream module built once, read-only
# at run time. docker build -t lean-check image, or --build-arg FC_COMMIT=<commit> for another commit.
FROM ubuntu:24.04@sha256:562111b88caa79c71391c0c4d3c2114a7d5c35915c20561fd893cb1e07929e6b

RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git python3 \
 && rm -rf /var/lib/apt/lists/* \
 && useradd --create-home --uid 10001 lean

USER lean
WORKDIR /home/lean
ENV ELAN_HOME=/home/lean/.elan PATH=/home/lean/.elan/bin:/usr/local/bin:/usr/bin:/bin

ARG ELAN_VERSION=4.4.0
ARG ELAN_SHA256=0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2
RUN curl -sSfL -o /tmp/elan.tar.gz https://github.com/leanprover/elan/releases/download/v${ELAN_VERSION}/elan-x86_64-unknown-linux-gnu.tar.gz \
 && echo "${ELAN_SHA256}  /tmp/elan.tar.gz" | sha256sum -c - \
 && tar -xzf /tmp/elan.tar.gz -C /tmp \
 && /tmp/elan-init -y --no-modify-path --default-toolchain none \
 && rm -f /tmp/elan.tar.gz /tmp/elan-init

ARG FC_COMMIT=9097e2f90e66d2f6244209cb1c07f7120d17ec53
RUN git init -q fc \
 && git -C fc fetch -q --depth 1 https://github.com/google-deepmind/formal-conjectures "${FC_COMMIT}" \
 && git -C fc checkout -q FETCH_HEAD \
 && test "$(git -C fc rev-parse HEAD)" = "${FC_COMMIT}"

WORKDIR /home/lean/fc
# Mathlib's build comes from its own cache, once per pin; every upstream module is then built here, so a check
# never writes into the project.
RUN lean --version && lake exe cache get
RUN lake build && lake build extract_names
RUN lake exe extract_names --exclude=fileFirstAdded,fileLastModified,subjects,formalProofs,moduleDocstrings > /tmp/names.json \
 && mkdir -p /home/lean/index && mv /tmp/names.json /home/lean/index/extract_names.json

# The reference proof a timeout is measured against: Left to Solve pull request 483 as merged, pinned by SHA-256.
USER root
RUN mkdir -p /opt/lean-check \
 && curl -sSfL -H 'Accept: application/vnd.github.raw+json' -o /opt/lean-check/reference.lean \
      "https://api.github.com/repositories/1471973920/contents/proofs/RefactorableNumber.zelinsky_refactorable_progression_conjecture.lean?ref=424119cca6bcfb8e882a325a81c69b4d9151e761" \
 && echo "0bae6de1ea2c321641a35aef531ec9c8bcd1754db5697481887f8b77433a229e  /opt/lean-check/reference.lean" | sha256sum -c -
COPY check.py hash_commands.py session.py statements.py reference.json /opt/lean-check/
USER lean
# Every #-command the toolchain and the pinned packages declare must be one check.py refuses.
RUN python3 -I /opt/lean-check/hash_commands.py --check "$(lean --print-prefix)/src/lean" /home/lean/fc /home/lean/fc/.lake/packages
RUN python3 -I /opt/lean-check/statements.py --commit "${FC_COMMIT}" --lean "$(cut -d: -f2 lean-toolchain)" \
      < /home/lean/index/extract_names.json > /home/lean/index/statements.json \
 && python3 -I /opt/lean-check/check.py --lint-only --decl "$(python3 -I -c 'import json; print(json.load(open("/opt/lean-check/reference.json"))["decl"])')" /opt/lean-check/reference.lean > /dev/null

ENV FC_COMMIT=${FC_COMMIT}
WORKDIR /home/lean
ENTRYPOINT ["python3", "-I", "/opt/lean-check/session.py"]
