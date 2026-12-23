# Migration

On 2026-12-19 the research repositories moved from the GitHub organization `ACACIA0047` to [TheorySwampland](https://github.com/TheorySwampland). Names and commits are unchanged.

Files pinned by recorded hashes, patches and raw records in this repository keep the old addresses. For a repository that TheorySwampland now holds, read `https://github.com/ACACIA0047/<name>` in them as `https://github.com/TheorySwampland/<name>`.

## Link

Files whose SHA-256 or Git blob hash is recorded elsewhere keep their original bytes, so some of their relative links no longer open:

* Copies under `input/` keep the links of their originals. Read such a link from the folder of the original, which the `README.md` or the manifest of that input names.

## Removed paper copies

On 2026-12-18 copies of papers under `research/froissart-growth-elastic-unitarity-lean/input/` were replaced with source notes. The checksum list [`work/verification/Input.sha256`](research/froissart-growth-elastic-unitarity-lean/work/verification/Input.sha256) is unchanged and still records them, so 9 of its entries do not match the current files. They match commit [`578bea79b5b7`](https://github.com/TheorySwampland/s-matrix-bootstrap--lean/tree/578bea79b5b71e2f02876bb6468d7820d111fcf3/research/froissart-growth-elastic-unitarity-lean/input).
