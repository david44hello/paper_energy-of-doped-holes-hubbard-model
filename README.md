# Strong Repulsion Gives the Holes in the Hubbard Model the Energy of a Liquid Drop at Every Light Doping

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/TFVQW.GLZQT  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25587402  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25587401

## Abstract

Take a few electrons out of an antiferromagnetic insulator with a strong repulsion U. Do the holes spread out, or do they gather? We study the Hubbard model with nearest neighbor hops on the square and on the cubic lattice (d = 2 and d = 3). We show that at large U the energy of the holes is that of gathered holes, however low the doping. Let R = (U/4)^(1/(d+2)), which is the order of the size of a ferromagnetic droplet around one hole. After the trivial part is subtracted, the energy of h holes looks like the energy of a liquid drop: it is R^(-2) times the sum of a volume term κ_d h, a term of the exact order h^(1-1/d) of a surface, and an error of at most ζh, where ζ is small for large U. The second term is larger than this error if U is large depending on h. This holds for every number of holes up to the density at which the ferromagnetic phase fills the lattice. The number κ_d is the energy per hole of a large ferromagnetic region with free holes in an undoped antiferromagnet. So at every fixed U that is large enough, the energy per hole of many holes stays close to κ_d R^(-2) down to zero doping, while before this was known only at hole densities of the order R^(-d). The jump of the chemical potential at half filling is smaller than the gap for one hole and one doubly occupied site, by at least a fixed multiple of R^(-2). For the t-J model with many holes we also describe the neighborhood of a typical hole, up to errors that are small if J is small, however low the doping: on every fixed multiple of the scale R it is one ferromagnet, in which the other holes form a free Fermi sea with a density that does not depend on the doping. We do not show that the holes form one connected region. The surface energy comes from a positive term in the trace inequalities of two earlier papers, which was not needed there.

## Contents

- `paper/energy_of_doped_holes_hubbard_model_v1.pdf`: the paper (v1, 18 pages).
- `paper/energy_of_doped_holes_hubbard_model_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:00:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981388** (`2026-12-24 04:19:06 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
