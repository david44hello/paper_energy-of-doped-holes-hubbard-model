# Strong Repulsion Gives the Holes in the Hubbard Model the Energy of a Liquid Drop at Every Light Doping

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/TFVQW.GLZQT  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25665073  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25587401

## Abstract

Take a few electrons out of an antiferromagnetic insulator with a strong repulsion U. Do the holes spread out, or do they gather? We study the Hubbard model with nearest neighbor hops on the square and on the cubic lattice (d = 2 and d = 3). We show that at large U the energy of the holes is that of gathered holes, however low the doping. Let R = (U/4)^(1/(d+2)), which is the order of the size of a ferromagnetic droplet around one hole. After the trivial part is subtracted, the energy of h holes looks like the energy of a liquid drop: it is R^(-2) times the sum of a volume term κ_d h, a term of the exact order h^(1-1/d) of a surface, and an error of at most ζh, where ζ is small for large U. The second term is larger than this error if U is large depending on h. This holds for every number of holes up to the density at which the ferromagnetic phase fills the lattice. The number κ_d is the energy per hole of a large ferromagnetic region with free holes in an undoped antiferromagnet. So at every fixed U that is large enough, the energy per hole of many holes stays close to κ_d R^(-2) down to zero doping, while before this was known only at hole densities of the order R^(-d). The jump of the chemical potential at half filling is smaller than the gap for one hole and one doubly occupied site, by at least a fixed multiple of R^(-2). For the t-J model with many holes we also describe the neighborhood of a typical hole, up to errors that are small if J is small, however low the doping: on every fixed multiple of the scale R it is one ferromagnet, in which the other holes form a free Fermi sea with a density that does not depend on the doping. We do not show that the holes form one connected region. The surface energy comes from a positive term in the trace inequalities of two earlier papers, which was not needed there.

## Lean 4 Verification

Lean 4 checked the proofs of Theorems 1.1 and 1.5 and Corollaries 1.2, 1.3, 1.4 and 1.6. All six use only Lean’s three standard axioms. No outside results are assumed. The command `lake comparator` compared the proofs with the six formal statements. The independent checker nanoda 0.4.32 also checked the exported proof library.

The proofs give energy bounds for the Hubbard and projected t-J models. For the t-J model, they bound the expected number of isolated holes. In the joint limit of Theorem 1.5, they give the distribution of the other holes and an estimate of the spin in a window around a typical hole. The library proves a gap inequality on finite lattices. The comparison of the chemical potential jump in the thermodynamic limit with the one-hole gap is outside the formalization. See [the statements and their scope](lean/README.md).

Lean 4 source: https://github.com/david44hello/paper_energy-of-doped-holes-hubbard-model/tree/main/lean

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_energy-of-doped-holes-hubbard-model/

## Contents

- `paper/energy_of_doped_holes_hubbard_model_v2.pdf`: the paper (v2, 18 pages).
- `paper/energy_of_doped_holes_hubbard_model_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.00`** — [`timestamps/v1.00/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_energy-of-doped-holes-hubbard-model/blob/main/timestamps/v1.00/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.00/SHA256SUMS.txt`](https://github.com/david44hello/paper_energy-of-doped-holes-hubbard-model/blob/main/timestamps/v1.00/SHA256SUMS.txt) (783 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 11:50:58 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 11:51 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_energy-of-doped-holes-hubbard-model/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_energy-of-doped-holes-hubbard-model/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:00:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981388** (`2026-12-24 04:19:06 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_energy-of-doped-holes-hubbard-model/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_energy-of-doped-holes-hubbard-model/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 18:45:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981721** (`2026-12-26 19:09:45 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
