# Nous Enterprises

**[Can Incomplete Generator Outage Records Reverse Transmission Investment Decisions?](https://nousentllc.github.io/Nous-enterprises/findings.html#generator-outage-records)**

[Read the PDF](https://nousentllc.github.io/Nous-enterprises/papers/generator-outage-records/OutageRecords.pdf) · [TeX, Lean and experiments (ZIP)](https://nousentllc.github.io/Nous-enterprises/papers/generator-outage-records/OutageRecords-Preprint.zip) · [Nous summary](https://nousentllc.github.io/Nous-enterprises/findings.html#generator-outage-records)

On a synthetic 17-bus grid, two patterns of generator availability produce the same distribution of reports. Each favors a different upgrade by 1 MWh of expected unserved energy. In one pattern, the reports hide available generation on just 2/3977 of the probability mass (about 0.05%). Equalizing the line ratings removes this reversal. The example shows how network limits can magnify a reporting error. Whether this happens in Texas or California remains open. The study uses no operator event histories.

**[When do outage records identify the better transmission upgrade?](https://zenodo.org/records/25832356/files/When-do-outage-records-identify-the-better-transmission-upgrade-v1.1.pdf)** · [DOI 10.5281/zenodo.25832356](https://doi.org/10.5281/zenodo.25832356) · [Hexagon](https://hexagonmath.org/abs/2612.13252v1) · [Summary](https://nousentllc.github.io/Nous-enterprises/findings.html#outage-paper-ii)

Justin Candler · Working paper v1.1 · December 31, 2026 · 69 pages

A transmission upgrade helps when a shortage at one end of the line coincides with spare generation at the other. Can a weekly outage report tell a planner which of two lines will help more?

**[Can a day of outage data identify the better transmission upgrade?](https://nousentllc.github.io/Nous-enterprises/papers/Outage_Data_and_Upgrade_Choice_v1.0.pdf)** · [Summary](https://nousentllc.github.io/Nous-enterprises/findings.html#outage-day)

Two outage distributions agree on every thermal unit’s status throughout the second day and on expected unserved energy for the existing grid. They still favor different transmission upgrades.

## Research guide

Reviewed 30 December 2026 · [Transmission working paper](papers/Outage_Chronology_and_Transmission_Rankings_v1.0.pdf) · [Source revision ea5658fe3](https://github.com/nousentllc/Nous-enterprises/tree/ea5658fe35e57892ef594b790301d2f8d44b0937)

### Manuscript and publication

The [public catalog](PUBLICATIONS.md) lists 39 entries. The new transmission study is a publicly available working paper. Use the versioned record for the work you cite and the separate software record when reproducing a calculation.

### Findings and implications

[Which outage measurements settle a transmission upgrade ranking?](https://nousentllc.github.io/Nous-enterprises/findings.html#outage-chronology) shows how seven changes in a block of 512 simulated outage histories can reverse a line choice under weekly foresight. An additional hourly mean settles the ranking on this sample.

[The Morphogenesis of Memory](https://doi.org/10.5281/zenodo.25517445) asks what information must survive a later withdrawal. [Separating forecast laws](https://doi.org/10.5281/zenodo.25465200) shows how using different worst-case forecasts can change a planning bound.

### Verification and Lean coverage

The [research library](https://nousentllc.github.io/Nous-enterprises/publications.html) links individual editions. Lean coverage belongs to specific statements in those editions. A preprint listing supplies no additional verification.

### Negative results and counterexamples

The memory retrieval experiment cleared its specified gain threshold on none of 114 graphs. Tighter forecast bounds in 55 of 72 cases do not establish as many changed decisions.

### Open questions

Does the same outage measurement work on an independent weather year? Do the forecast results transfer beyond four days and synthetic demand? Which retrieval interventions would change decisions after evidence withdrawal?

### Versions and reproduction

Follow the edition, then its proof or replication record. Count a mirrored preprint once. The [recent findings](https://nousentllc.github.io/Nous-enterprises/findings.html) give the study context.

Research in mathematical verification, memory and computational architecture, energy systems, and human–AI research methods.

[Meet Uriel](https://nousentllc.github.io/Nous-enterprises/uriel.html) · [About Nous](https://nousentllc.github.io/Nous-enterprises/about.html) · [Recent findings](https://nousentllc.github.io/Nous-enterprises/findings.html) · [Search publications](https://nousentllc.github.io/Nous-enterprises/publications.html) · [Citation and software index](PUBLICATIONS.md)

The December 31, 2026 catalog has 39 entries, including 36 Zenodo editions, one alphaXiv-only entry, two Nous-only working papers and 17 links to Hexagon preprints. Cite the edition you used. The VP–VNP audit and three grid studies also link to separate software records.

## New in December

- [Outage chronology and transmission rankings](https://nousentllc.github.io/Nous-enterprises/papers/Outage_Chronology_and_Transmission_Rankings_v1.0.pdf) compares two equal-cost line uprates in a 73-bus reliability model. [Study summary](https://nousentllc.github.io/Nous-enterprises/findings.html#outage-chronology)

- [The Morphogenesis of Memory](https://doi.org/10.5281/zenodo.25517445) shows how two histories that support the same decision today can require different decisions after a source withdrawal. The retrieval experiment found no gain above the specified threshold on any of 114 graphs.
- [How Much Can Separating Forecast Laws Cost?](https://doi.org/10.5281/zenodo.25465200) asks what happens when two parts of the same decision use different worst-case forecasts. A shared forecast tightened 55 of 72 bounds in a four-day example with synthetic demand.
- Two existing reports are now on Hexagon. [Exact dyadic densities](https://hexagonmath.org/abs/2612.06173v1) identifies the first depth that separates two density classes. [The VP–VNP audit](https://hexagonmath.org/abs/2612.06172v1) examines how formal statements correspond to their mathematical interpretation.
- [Three grid studies](https://nousentllc.github.io/Unified-Energy-Valuation-Framework---ASCDE-Modeling-Stack/) examine how resource credits, contingency timing and procurement alternatives affect planning decisions in constructed cases.

## Public research and reproducibility

- [Mathematical study index](https://github.com/nousentllc/riemann-hypothesis/blob/main/STUDIES.md)
- [Energy research and valuation](https://github.com/nousentllc/UEVF)
- [Computationally Recoverable Grid Capability](https://github.com/nousentllc/CRGC-Paper-I)
- [File-Native Epistemic Governance and ULG](https://github.com/nousentllc/Uriel-Library-Governance)

Publication status, proof coverage and empirical support are separate. Consult each work's assumptions, limitations, source package and verification record. Licenses apply per work and component.
