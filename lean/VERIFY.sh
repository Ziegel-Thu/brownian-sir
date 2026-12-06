#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake build LSSAudit
lake env lean src/LSSAudit.lean
