# Formal companion to Can Incomplete Generator Outage Records Reverse Transmission Investment Decisions?

Lean 4.37.1, revision 6be762c4573d467cf3159beda61a8e74cc269a36. The source imports Std. All declarations below are from [Reversal.lean](Lean/Reversal.lean). Their exact types and transitive axiom reports come from the [first clean build](Lean/proofs/first/audit.log). Both builds matched. See the [proof term indices](Lean/proofs/coverage.json) for each declaration.

| Object | SHA-256 |
|---|---|
| Lean source | b6f551d4e6c3de0758a0694ec2b683ce6d70c8a38a5736333f79c3688a199d63 |
| First module | b9f008bf9480d34c0b10c73606fee20bb903ed9c697d5c38f3e4af38063d2af4 |
| First export | 295b79ea0b667845aefd03780e571f1e167ad13efe79cbbde192040bb97e4576 |
| Second export | 295b79ea0b667845aefd03780e571f1e167ad13efe79cbbde192040bb97e4576 |

The archive audit checks every root for a type and proof value, matching transitive axioms, inclusion in the Lean4Lean port replay and Nanoda declaration output. Other checker results apply to the entire indicated module or export. Acceptance is conditional on the selected checker, its trusted imports and the stated axioms. No proof of the engineering implementation, claim of priority or independent formal statement comparison follows.

Standard and hardened Lean both accepted the module and export. Both export logs identify the default kernel. Con-ron and con-leche accepted 4,153 declarations each in verified mode. Nanoda reported 4,492 without errors. These tools share the export path. The local Lean4Lean port accepted the module with 322 additions. The installed version failed to parse its header. Port revision, patch and earlier port controls are in Lean/port. They are separate from checks of this manuscript.

In the original 55-target baseline an initial attempt used a nested output location beneath the parent workspace pin. The exporter resolved an incompatible Lean 4.36.0 import. We reran both clean builds under the project pin with the output directories inside that project. The failed attempt is excluded from proof evidence and recorded in Verification/environment.txt. The baseline replay used unchanged source. The present version appends eight targets. The expanded verification was run in a separate pinned directory.


## Section 8. Identical records and opposite optimal designs

Algebraic expectations, probability bookkeeping, margin thresholds and the explicit 17-bus case. The graph, construction of the law, extrapolation to large ladders and real interval use the written argument.

### Reversal.expectedContrast

```text
Reversal.expectedContrast : ∀ (s p : Rat), Reversal.reportScore s p = 1 - s * p ∧ Reversal.reportBase s p = 1 + s * p
'Reversal.expectedContrast' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.correctionWidth

```text
Reversal.correctionWidth : ∀ (s p w : Rat),
  Reversal.reportScore s (p - w) - Reversal.reportScore s p = s * w ∧
    Reversal.reportBase s p - Reversal.reportBase s (p - w) = s * w
'Reversal.correctionWidth' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.decisionBand

```text
Reversal.decisionBand : ∀ (s p : Rat),
  (100 * Reversal.reportScore s p < -Reversal.reportBase s p ↔ 101 < 99 * (s * p)) ∧
    (Reversal.reportBase s p < 100 * Reversal.reportScore s p ↔ 101 * (s * p) < 99)
'Reversal.decisionBand' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.commonReport

```text
Reversal.commonReport : ∀ (t w : Rat),
  t ≤ 1 →
    0 ≤ w → w ≤ t → 0 ≤ t ∧ 0 ≤ t - w ∧ 0 ≤ 1 - t ∧ t - w + w = t ∧ t - w + w + (1 - t) = 1 ∧ 1 - t + w = 1 - (t - w)
'Reversal.commonReport' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.oppositeWorlds

```text
Reversal.oppositeWorlds : ∀ (s t : Rat),
  s * t = 2 →
    Reversal.reportScore s t = -1 ∧
      Reversal.reportBase s t = 3 ∧
        Reversal.reportScore s (t - t) = 1 ∧
          Reversal.reportBase s (t - t) = 1 ∧
            100 * Reversal.reportScore s t < -Reversal.reportBase s t ∧
              Reversal.reportBase s (t - t) < 100 * Reversal.reportScore s (t - t)
'Reversal.oppositeWorlds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.leafExample

```text
Reversal.leafExample : have t := 2 / 3977;
0 < t ∧
  t < 1 / 1000 ∧
    Reversal.swing 7 * t = 2 ∧
      Reversal.reportScore (Reversal.swing 7) t = -1 ∧ Reversal.reportScore (Reversal.swing 7) 0 = 1
'Reversal.leafExample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Section 6. Constant baseline

One percent of the baseline is the unit. The proof inducts on switches and excludes a 99th switch. The reduction from feasible losses to a normalized scalar sequence is in the paper.

### Reversal.switchBudget

```text
Reversal.switchBudget : ∀ (M : Nat → Rat) (n : Nat),
  1 < M 0 → (∀ (i : Nat), i < n → M i + 1 < M (i + 1)) → Reversal.countGaps n < M n
'Reversal.switchBudget' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.switchCeiling

```text
Reversal.switchCeiling : ∀ (M : Nat → Rat) (n : Nat),
  1 < M 0 → (∀ (i : Nat), i < n → M i + 1 < M (i + 1)) → (∀ (i : Nat), i ≤ n → M i ≤ 100) → n ≤ 98
'Reversal.switchCeiling' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Sections 4–5. The observation rule

Identities and witnesses for available masses, sign and total. Probability models are supplied by the paper.

### Reversal.productLaw

```text
Reversal.productLaw : ∀ (p q r : Rat),
  Reversal.total (Reversal.independent p q r) = r ∧ Reversal.contrast (Reversal.independent p q r) = -(p - q) * r
'Reversal.productLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.change

```text
Reversal.change : ∀ (x m : Reversal.Cells),
  Reversal.contrast (Reversal.hide x m) = Reversal.contrast x + m.a - m.b ∧
    Reversal.total (Reversal.hide x m) = Reversal.total x - Reversal.total m
'Reversal.change' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.uniform

```text
Reversal.uniform : ∀ (p q r k : Rat),
  Reversal.contrast (Reversal.hide (Reversal.independent p q r) (Reversal.independent p q (k * r))) =
    Reversal.contrast (Reversal.independent p q ((1 - k) * r))
'Reversal.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.uniformProduct

```text
Reversal.uniformProduct : ∀ (p q r k : Rat),
  have y := Reversal.hide (Reversal.independent p q r) (Reversal.independent p q (k * r));
  Reversal.contrast y = -(p - q) * Reversal.total y
'Reversal.uniformProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.original

```text
Reversal.original : Reversal.admissible Reversal.truth Reversal.selective ∧
  75 * Reversal.contrast Reversal.truth = -9 ∧
    75 * Reversal.contrast (Reversal.hide Reversal.truth Reversal.selective) = 27 / 4 ∧
      75 *
            Reversal.contrast
              (Reversal.independent (1 / 2) (3 / 10)
                (Reversal.total (Reversal.hide Reversal.truth Reversal.selective))) =
          -9 / 2 ∧
        Reversal.flip Reversal.truth Reversal.selective (1 / 5) (1 / 125)
'Reversal.original' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.targeted

```text
Reversal.targeted : have m := { a := 129 / 1000, b := 0, c := 0, e := 0 };
Reversal.admissible Reversal.truth m ∧
  Reversal.flip Reversal.truth m (1 / 5) (1 / 125) ∧
    75 * Reversal.contrast (Reversal.hide Reversal.truth m) = 27 / 40 ∧
      75 * -(1 / 5) * Reversal.total (Reversal.hide Reversal.truth m) = -1413 / 200
'Reversal.targeted' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.noUniformFlip

```text
Reversal.noUniformFlip : ∀ (p q r k t : Rat),
  0 ≤ t → ¬Reversal.flip (Reversal.independent p q r) (Reversal.independent p q (k * r)) (p - q) t
'Reversal.noUniformFlip' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.restricted

```text
Reversal.restricted : ∀ (k : Rat),
  0 ≤ k →
    k ≤ 1 →
      Reversal.admissible Reversal.truth (Reversal.xOnly k) ∧
        (Reversal.flip Reversal.truth (Reversal.xOnly k) (1 / 5) (1 / 125) ↔ 64 / 105 < k)
'Reversal.restricted' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.indistinguishable

```text
Reversal.indistinguishable : have y := Reversal.hide Reversal.truth Reversal.selective;
Reversal.admissible y { a := 0, b := 0, c := 0, e := 0 } ∧
  Reversal.hide y { a := 0, b := 0, c := 0, e := 0 } = y ∧
    Reversal.contrast Reversal.truth < -(1 / 125) ∧ 1 / 125 < Reversal.contrast y
'Reversal.indistinguishable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Section 4. Omission bounds

Rational cell allocation, envelope and attainment, strict inequalities and numerical endpoints.

### Reversal.sharp

```text
Reversal.sharp : ∀ (x : Reversal.Cells) (d t w : Rat),
  Reversal.valid x →
    0 < d →
      ((∃ m, Reversal.admissible x m ∧ Reversal.total m ≤ w ∧ Reversal.flip x m d t) ↔
        ∃ u, 0 ≤ u ∧ u ≤ x.a ∧ u ≤ w ∧ t - Reversal.contrast x < u ∧ t < d * (Reversal.total x - u))
'Reversal.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.frontier

```text
Reversal.frontier : ∀ (x : Reversal.Cells) (d t w : Rat),
  Reversal.valid x →
    0 < d →
      0 ≤ t - Reversal.contrast x →
        ((∃ m, Reversal.admissible x m ∧ Reversal.total m ≤ w ∧ Reversal.flip x m d t) ↔
          t - Reversal.contrast x < w ∧
            t - Reversal.contrast x < x.a ∧ t - Reversal.contrast x < Reversal.total x - t / d)
'Reversal.frontier' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.exactBudget

```text
Reversal.exactBudget : ∀ (w : Rat),
  (∃ m,
      Reversal.admissible Reversal.truth m ∧ Reversal.total m ≤ w ∧ Reversal.flip Reversal.truth m (1 / 5) (1 / 125)) ↔
    16 / 125 < w
'Reversal.exactBudget' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.envelope

```text
Reversal.envelope : ∀ (x m : Reversal.Cells),
  Reversal.admissible x m →
    Reversal.contrast (Reversal.hide x m) ≤ Reversal.contrast x + Reversal.gain x (Reversal.total m)
'Reversal.envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.attain

```text
Reversal.attain : ∀ (x : Reversal.Cells) (w : Rat),
  Reversal.valid x →
    0 ≤ w →
      w ≤ Reversal.total x →
        ∃ m,
          Reversal.admissible x m ∧
            Reversal.total m = w ∧ Reversal.contrast (Reversal.hide x m) = Reversal.contrast x + Reversal.gain x w
'Reversal.attain' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.fixedMass

```text
Reversal.fixedMass : ∀ (x : Reversal.Cells) (w d t : Rat),
  Reversal.valid x →
    0 ≤ w →
      w ≤ Reversal.total x →
        ((∃ m, Reversal.admissible x m ∧ Reversal.total m = w ∧ Reversal.flip x m d t) ↔
          t < Reversal.contrast x + Reversal.gain x w ∧ t < d * (Reversal.total x - w))
'Reversal.fixedMass' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.strictWindow

```text
Reversal.strictWindow : ∀ (w : Rat),
  0 ≤ w →
    w ≤ Reversal.total Reversal.truth →
      ((∃ m,
          Reversal.admissible Reversal.truth m ∧
            Reversal.total m = w ∧ Reversal.flip Reversal.truth m (1 / 5) (1 / 125)) ↔
        16 / 125 < w ∧ w < 14 / 25)
'Reversal.strictWindow' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Section 5. Audit and controls

Rational completions of the observation table and the effect of paired reporting. The two-hour filter is separately enumerated.

### Reversal.sameReports

```text
Reversal.sameReports : ∀ (x : Reversal.Cells),
  Reversal.consistent x →
    ∃ m,
      Reversal.admissible x m ∧
        Reversal.hide x m = Reversal.hide Reversal.truth Reversal.selective ∧ Reversal.total m = 3 / 10
'Reversal.sameReports' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.identifiedSet

```text
Reversal.identifiedSet : ∀ (z : Rat),
  (∃ x, Reversal.consistent x ∧ 75 * Reversal.contrast x = z) ↔ -63 / 4 ≤ z ∧ z ≤ 45 / 4
'Reversal.identifiedSet' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.auditBand

```text
Reversal.auditBand : ∀ (h : Rat), (3 / 5 < 27 / 4 - 75 * h ↔ h < 41 / 500) ∧ (27 / 4 - 75 * h < -(3 / 5) ↔ 49 / 500 < h)
'Reversal.auditBand' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.pairedShift

```text
Reversal.pairedShift : ∀ (x y : Reversal.Cells),
  Reversal.contrast (Reversal.applyHalf x) - Reversal.contrast (Reversal.applyHalf y) =
    Reversal.contrast x - Reversal.contrast y + (x.a - y.a) * (1 / 2)
'Reversal.pairedShift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.pairedFailure

```text
Reversal.pairedFailure : Reversal.total Reversal.dependent = Reversal.total Reversal.truth ∧
  Reversal.dependent.a ≤ 35 / 100 ∧
    Reversal.dependent.b ≤ 15 / 100 ∧
      Reversal.dependent.c ≤ 35 / 100 ∧
        Reversal.dependent.e ≤ 15 / 100 ∧
          Reversal.admissible Reversal.dependent (Reversal.halfMask Reversal.dependent) ∧
            Reversal.admissible Reversal.truth (Reversal.halfMask Reversal.truth) ∧
              75 * Reversal.contrast Reversal.dependent = -33 / 4 ∧
                75 * Reversal.contrast Reversal.truth = -9 ∧
                  75 * Reversal.contrast (Reversal.applyHalf Reversal.dependent) = 3 / 2 ∧
                    75 * Reversal.contrast (Reversal.applyHalf Reversal.truth) = -9 / 8
'Reversal.pairedFailure' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Section 6. Restoration timing

Sum identities and sign inequalities. The sequence index starts at zero for one offline day. Some scores multiply by 16 to remove denominators. The probability-to-score reduction and feasibility of the policy use the written argument.

### Reversal.independentPaths

```text
Reversal.independentPaths : ∀ (n : Nat),
  have u := (Reversal.pair n).fst + (Reversal.pair n).snd;
  have z :=
    if n % 2 = 0 then (Reversal.pair n).snd - (Reversal.pair n).fst else (Reversal.pair n).fst - (Reversal.pair n).snd;
  have b := 4 * u + 3;
  have j := 4 * z - 3;
  have p := 2 * (z - u) - 3;
  100 * p < -b ∧ if n % 2 = 0 then 100 * j < -b else b < 100 * j
'Reversal.independentPaths' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.mildInvariant

```text
Reversal.mildInvariant : ∀ (n : Nat),
  have u := (Reversal.mild n).fst;
  have m := (Reversal.mild n).snd;
  1 ≤ m ∧ 21 * m = u + 20 ∧ (n = 0 ∨ 31 / 10 ≤ u)
'Reversal.mildInvariant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.mildStep

```text
Reversal.mildStep : ∀ (m : Rat), 21 / 10 * m - m = 11 / 10 * m
'Reversal.mildStep' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.pathSum

```text
Reversal.pathSum : ∀ (o e : Rat),
  have z := e - o;
  have u := o + e;
  have j := 1 / 4 * z + 3 / 4 * (1 / 4) * -1;
  have p := 1 / 4 * ((z + -o + (e - u) + -u) * (1 / 4)) + 3 / 16 * -1;
  have b := 1 / 4 * u + 3 / 16;
  16 * j = 4 * z - 3 ∧ 16 * p = 2 * (z - u) - 3 ∧ 16 * b = 4 * u + 3
'Reversal.pathSum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.mildFlip

```text
Reversal.mildFlip : ∀ (n : Nat),
  have u := (Reversal.mild n).fst;
  have m := (Reversal.mild n).snd;
  have z := if n % 2 = 0 then -m else m;
  have b := 4 * u + 3;
  have j := 4 * z - 3;
  have p := 2 * (z - u) - 3;
  100 * p < -b ∧ if n % 2 = 0 then 100 * j < -b else b < 100 * j
'Reversal.mildFlip' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Section 6. Additional constructions and switching costs

Auxiliary block and score variants and the growth condition. The scalar induction in growthPath gives a weak bound. Strict growth for positive switch count follows from the strict steps in the text.

### Reversal.nextBlock

```text
Reversal.nextBlock : ∀ (a b u w : Rat),
  0 ≤ a → 0 ≤ b → a + b = u → 2 * u ≤ w → 0 < u → 100 * (b + w - a) > u + w ∧ 100 * (a + w - b) > u + w
'Reversal.nextBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.alternating

```text
Reversal.alternating : ∀ (n : Nat),
  0 ≤ (Reversal.pair n).snd ∧
    (Reversal.pair n).fst + (Reversal.pair n).snd = 3 ^ n ∧
      3 ^ n < 100 * ((Reversal.pair n).fst - (Reversal.pair n).snd)
'Reversal.alternating' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.blockBounds

```text
Reversal.blockBounds : ∀ (n : Nat),
  have a := (Reversal.pair n).fst;
  have b := (Reversal.pair n).snd;
  1 ≤ a + b ∧ 0 ≤ b ∧ a + b ≤ 3 * (a - b) ∧ (n = 0 ∨ 3 ≤ a + b ∧ 3 * (a - b) ≤ 2 * (a + b))
'Reversal.blockBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.combined

```text
Reversal.combined : ∀ (n : Nat),
  have u := (Reversal.pair n).fst + (Reversal.pair n).snd;
  have z :=
    if n % 2 = 0 then (Reversal.pair n).snd - (Reversal.pair n).fst else (Reversal.pair n).fst - (Reversal.pair n).snd;
  100 * Reversal.productScore z u < -Reversal.baseLoss u ∧
    if n % 2 = 0 then 100 * Reversal.joint z < -Reversal.baseLoss u else Reversal.baseLoss u < 100 * Reversal.joint z
'Reversal.combined' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.growthStep

```text
Reversal.growthStep : ∀ (a c d v : Rat), a ≤ c → d ≤ v → v < 100 * (d - c) → 100 * a < 99 * d
'Reversal.growthStep' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.growthPath

```text
Reversal.growthPath : ∀ (peak : Nat → Rat) (n : Nat),
  (∀ (i : Nat), i < n → 100 * peak i < 99 * peak (i + 1)) → 100 ^ n * peak 0 ≤ 99 ^ n * peak n
'Reversal.growthPath' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Section 7. Measurement design

Dates 0 through N, ordered splitting and error-count arithmetic. Identification with one adversarial error under adaptive questioning is tested separately.

### Reversal.boundaryQueries

```text
Reversal.boundaryQueries : ∀ (label : Nat → Nat) (q : Nat → Prop) (N : Nat),
  Reversal.enough label q N ↔ ∀ (i : Nat), i < N → label i ≠ label (i + 1) → q i
'Reversal.boundaryQueries' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.uniqueSeparator

```text
Reversal.uniqueSeparator : ∀ (i k : Nat), ¬(i ≤ k ↔ i + 1 ≤ k) ↔ k = i
'Reversal.uniqueSeparator' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.depthCapacity

```text
Reversal.depthCapacity : ∀ (h n : Nat), Reversal.Search h n ↔ n ≤ 2 ^ h
'Reversal.depthCapacity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.answerErrors

```text
Reversal.answerErrors : ∀ (m e : Nat), (∃ a b, a + b = m ∧ a ≤ e ∧ b ≤ e) ↔ m ≤ 2 * e
'Reversal.answerErrors' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Section 8. Transport and tree reduction

Cut inequalities, perturbation bounds and a single phase propagation step. The residual-network theorem, storage expansion and induction on a forest are written proofs.

### Reversal.cutChange

```text
Reversal.cutChange : ∀ {I : Type} (f g : I → Rat) (i j : I) (w : Rat),
  (∀ (k : I), f i ≤ f k) →
    (∀ (k : I), g j ≤ g k) → (∀ (k : I), f k ≤ g k ∧ g k ≤ f k + w) → 0 ≤ g j - f i ∧ g j - f i ≤ w
'Reversal.cutChange' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.transportBound

```text
Reversal.transportBound : ∀ (a b c d w : Rat),
  0 ≤ c - a ∧ c - a ≤ w → 0 ≤ d - b ∧ d - b ≤ w → -w ≤ c - d - (a - b) ∧ c - d - (a - b) ≤ w
'Reversal.transportBound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.flowMargin

```text
Reversal.flowMargin : ∀ (a b c d e f w : Rat),
  0 ≤ c - a ∧ c - a ≤ w →
    0 ≤ d - b ∧ d - b ≤ w →
      0 ≤ f - e ∧ f - e ≤ w →
        have shift := 100 * (c - d) - f - (100 * (a - b) - e);
        -101 * w ≤ shift ∧ shift ≤ 100 * w
'Reversal.flowMargin' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.radialEdge

```text
Reversal.radialEdge : ∀ (theta flow b : Rat), 0 < b → ∃ child, b * (theta - child) = flow
'Reversal.radialEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.sharedShift

```text
Reversal.sharedShift : ∀ (a b c d u v : Rat), c - a = u → d - b = v → c - d - (a - b) = u - v
'Reversal.sharedShift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Section 8. Multiple paths

Intermediate phase and reduced dispatch constraints for the two hours. The parameter k represents half the path count in the written graph.

### Reversal.harmonic

```text
Reversal.harmonic : ∀ (a m b : Rat), a - m = m - b → 2 * (a - m) = a - b
'Reversal.harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.dcCap

```text
Reversal.dcCap : ∀ (k x y u : Rat), 0 ≤ k → x ≤ 1 → y - x ≤ u → Reversal.served k x y ≤ 2 * k + 1 + (k + 1) * u
'Reversal.dcCap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.dcWitness

```text
Reversal.dcWitness : ∀ (k : Rat),
  0 ≤ k →
    Reversal.served k 1 2 = 3 * k + 2 ∧
      Reversal.served k 1 1 = 2 * k + 1 ∧
        3 * k + 2 - Reversal.served k 1 1 = k + 1 ∧ ∃ t, 1 ≤ t ∧ t ≤ 2 ∧ Reversal.served k t t = 3 * k + 2
'Reversal.dcWitness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.dcGap

```text
Reversal.dcGap : ∀ (k : Rat),
  0 ≤ k →
    (∀ (x y : Rat), x ≤ 1 → y - x ≤ 0 → 3 * k + 2 - Reversal.served k x y ≥ k + 1) ∧
      3 * k + 2 - Reversal.served k 1 1 = k + 1 ∧ ∃ t, 1 ≤ t ∧ t ≤ 2 ∧ Reversal.served k t t = 3 * k + 2
'Reversal.dcGap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.hourTwoBound

```text
Reversal.hourTwoBound : ∀ (k x y : Rat),
  0 ≤ k → y ≤ 2 → Reversal.injectA k x y ≤ 2 * k → Reversal.served k x y ≤ 2 * k + 2
'Reversal.hourTwoBound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.hourTwoWitness

```text
Reversal.hourTwoWitness : ∀ (k : Rat),
  1 ≤ k →
    Reversal.served k 0 2 = 2 * k + 2 ∧
      Reversal.injectA k 0 2 = 2 * k ∧
        Reversal.served k (-1) 3 = 2 * k + 3 ∧
          Reversal.injectA k (-1) 3 = 2 * k - 1 ∧ 0 ≤ Reversal.injectA k (-1) 3 ∧ Reversal.injectA k (-1) 3 ≤ 2 * k
'Reversal.hourTwoWitness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.strictDC

```text
Reversal.strictDC : ∀ (k : Rat),
  1 ≤ k →
    have before := 1 - 0;
    have after := 1 - (k + 1);
    100 * before > 1 ∧ 100 * after < -(k + 2) ∧ before - after = k + 1
'Reversal.strictDC' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Section 8. Ladder

Recurrence, inequalities and strict contrast. The full graph reduction and the two-hour implementation of the leaf are outside Lean.

### Reversal.harmonicStep

```text
Reversal.harmonicStep : ∀ (n : Nat),
  (Reversal.ladder (n + 1)).fst = 3 * (Reversal.ladder n).fst + (Reversal.ladder n).snd ∧
    (Reversal.ladder (n + 1)).snd = (Reversal.ladder (n + 1)).fst - (Reversal.ladder n).fst ∧
      (Reversal.ladder (n + 2)).fst = 4 * (Reversal.ladder (n + 1)).fst - (Reversal.ladder n).fst
'Reversal.harmonicStep' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.ladderGrowth

```text
Reversal.ladderGrowth : ∀ (n : Nat),
  3 ^ n ≤ (Reversal.ladder n).fst ∧ 1 ≤ (Reversal.ladder n).fst ∧ 0 ≤ (Reversal.ladder n).snd
'Reversal.ladderGrowth' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.ladderSize

```text
Reversal.ladderSize : ∀ (n : Nat),
  3 ^ n + 1 ≤ 2 * Reversal.swing n ∧ 1 ≤ Reversal.swing n ∧ Reversal.swing n ≤ Reversal.limit n
'Reversal.ladderSize' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.ladderBound

```text
Reversal.ladderBound : ∀ (n : Nat) (p q f : Rat),
  p - (Reversal.swing n - 1) * q = Reversal.limit n * f →
    f ≤ 1 → q ≤ 0 → Reversal.limit n + Reversal.swing n - (p + q) ≥ Reversal.swing n
'Reversal.ladderBound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.ladderDispatch

```text
Reversal.ladderDispatch : ∀ (n : Nat),
  have m := Reversal.limit n;
  have s := Reversal.swing n;
  m + s - 1 - (s - 1) * 1 = m ∧ m + s ≤ 2 * m ∧ m + s - m = s
'Reversal.ladderDispatch' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.ladderStrict

```text
Reversal.ladderStrict : ∀ (n : Nat),
  have s := Reversal.swing (n + 1);
  100 * (1 - s) < -(1 + s) ∧ 1 - (1 - s) = s
'Reversal.ladderStrict' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reversal.sixteenBuses

```text
Reversal.sixteenBuses : Reversal.swing 7 = 3977 ∧ Reversal.limit 7 = 10864
'Reversal.sixteenBuses' depends on axioms: [propext, Classical.choice, Quot.sound]
```
