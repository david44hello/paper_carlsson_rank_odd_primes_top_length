# For Top-Length and Volume-Form Criteria, Carlsson's (1986) Rank Conjecture Holds

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/SVSTM.CFPBK  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25846505  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25827148

## Abstract

Let p be an odd prime, let h ≥ 1, let E = (ℤ/p)^h, and let X be a connected nonempty finite free E-CW complex whose ordinary mod-p cohomology M = H*(X; 𝔽_p) is generated as a unital algebra by its first nonzero positive group V in odd degree m, with J^p V = 0 for the group-algebra augmentation ideal J, length-graded pieces M_i = H^(im)(X; 𝔽_p), and highest occupied degree sm. Carlsson's (1986) rank conjecture predicts dim_(𝔽_p) M ≥ 2^h without Poincaré duality or trivial-action hypotheses; call dim_(𝔽_p) M < 2^h a deficit. First, at top length s = h − 1, we prove dim_(𝔽_p) M ≥ 2^h in every rank h ≥ 1 for every prime p ≥ 5 whenever m > 1, and for m = 1 at every prime p ≥ 7 whenever the E-action on the top group M_(h−1) lifts to a finite free ℤ_(p)-module (while without a lift, a deficit forces p to divide dim_(𝔽_p) M_(h−1)). For arbitrary top length s < h and p ≥ 5 with m > 1, we prove dim_(𝔽_p) M ≥ 2^h whenever a primitive invariant rational top functional reducing nonvanishingly on invariants defines an alternating s-form τ whose exterior algebra modulo its annihilator has dimension below 2^(s+1), or which is a sum of at most three rational volume forms on quotients with E-stable kernels, and under a deficit we prove linear excess lower bounds on rational multiplication into degree sm (unconditionally on M_s for p ≥ 7, and also at p = 5 when p ∤ dim M_s or the rational top action is trivial). Second, at p = 3 and s = h − 1 (h ≥ 2), we prove dim_(𝔽_3) M ≥ 2^h in every rank whenever dim_(𝔽_3) M_(h−1) ≥ 3 (with m > 1, or m = 1 and a ℤ_(3)-lattice lift, via a sharp cubic separation theorem showing that any spanning set of lines in 𝔽_3^n with no isolating homogeneous cubic has size at least 3n), and whenever dim_(𝔽_3) M_(h−1) = 2 (including m = 1 with no lift assumption, via a theorem on decomposable members in pencils of alternating forms); for m > 1, every remaining hypothetical deficit reduces to dim_(𝔽_3) M_(h−1) = 1 with a 3-adic top product splitting into a unique ramified conjugate pair of volume forms differing to first order. Third, combining odd-prime symmetric-group sign-homology and operad-corrected product-representative bounds with character projections, mixed second differences, strict transfer estimates for separately varying directions, single-occurrence assignment bounds, surviving-evaluation and exterior-factor filtrations, a projective dual-plane obstruction, and three vertical lifts in logarithmic coordinates, we prove dim_(𝔽_3) M ≥ 2^h at p = 3 with m > 1 and s = h − 1 through rank 2 ≤ h ≤ 26, and show that a deficit in any rank would force characteristic-zero support dimension at least (h − 1) + 20 and relative character rank at least 12. The unrestricted odd-prime topological conjecture remains open.

## Contents

- `paper/carlsson_rank_odd_primes_top_length_v2.pdf`: the paper (v2, 323 pages).
- `paper/carlsson_rank_odd_primes_top_length_v2.tex`: its LaTeX source.
- `lean/`: Lean 4 proofs and verification instructions (see [lean/README.md](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_carlsson_rank_odd_primes_top_length/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_carlsson_rank_odd_primes_top_length/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 09:10:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982419** (`2026-12-31 09:14:53 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_carlsson_rank_odd_primes_top_length/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_carlsson_rank_odd_primes_top_length/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 20:35:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982512** (`2026-12-31 20:53:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
