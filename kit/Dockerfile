# The checker for contract property kits. Lean, the model and Challenge.lean come from the admitted kit, mounted at
# /kit; this image holds only the tools and the check. From the repository root:
#   docker build -f kit/Dockerfile -t lean-check-kit .
FROM ubuntu:24.04@sha256:562111b88caa79c71391c0c4d3c2114a7d5c35915c20561fd893cb1e07929e6b

RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git python3 \
 && rm -rf /var/lib/apt/lists/* \
 && useradd --create-home --uid 10001 lean

COPY image/check.py kit/kit.py /opt/lean-check/
USER lean
# The kit is built by another user than the one that checks; lake runs git in its packages, and git refuses
# repositories another user owns unless told otherwise.
ENV ELAN_HOME=/kit/elan HOME=/kit/home PATH=/kit/elan/bin:/usr/local/bin:/usr/bin:/bin \
    GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0=*
WORKDIR /home/lean
ENTRYPOINT ["python3", "-I", "/opt/lean-check/kit.py"]
