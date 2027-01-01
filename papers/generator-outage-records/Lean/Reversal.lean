import Std
namespace Reversal

-- Order of cells: available exporter and importer deficits 10, 01, 00, 11.
structure Cells where
  a : Rat
  b : Rat
  c : Rat
  e : Rat

def total (x : Cells) := x.a + x.b + x.c + x.e
def contrast (x : Cells) := x.b - x.a
def independent (p q r : Rat) : Cells :=
  ⟨p*(1-q)*r,(1-p)*q*r,(1-p)*(1-q)*r,p*q*r⟩
def hide (x m : Cells) : Cells :=
  ⟨x.a-m.a,x.b-m.b,x.c-m.c,x.e-m.e⟩
def valid (x : Cells) : Prop := 0 ≤ x.a ∧ 0 ≤ x.b ∧ 0 ≤ x.c ∧ 0 ≤ x.e
def admissible (x m : Cells) : Prop := valid m ∧ valid (hide x m)
def flip (x m : Cells) (d t : Rat) : Prop :=
  t < contrast (hide x m) ∧ t < d * total (hide x m)

theorem productLaw (p q r : Rat) :
    total (independent p q r) = r ∧ contrast (independent p q r) = -(p-q)*r := by
  unfold total contrast independent
  constructor <;> dsimp <;> grind

theorem change (x m : Cells) :
    contrast (hide x m) = contrast x + m.a - m.b ∧
    total (hide x m) = total x - total m := by
  unfold contrast total hide
  constructor <;> dsimp <;> grind

-- Exact feasibility under an upper budget: any feasible mask can be
-- replaced by one supported only on cell 10 with no larger budget.
theorem sharp (x : Cells) (d t w : Rat) (hx : valid x) (hd : 0 < d) :
    (∃ m, admissible x m ∧ total m ≤ w ∧ flip x m d t) ↔
    ∃ u : Rat, 0 ≤ u ∧ u ≤ x.a ∧ u ≤ w ∧ t - contrast x < u ∧
      t < d * (total x - u) := by
  constructor
  · rintro ⟨m,⟨hm,hr⟩,hw,hj,hn⟩
    have he := change x m
    have hl : m.a ≤ total m := by unfold valid at hm; unfold total; grind
    have hm' := Rat.mul_le_mul_of_nonneg_left hl (show 0 ≤ d by grind)
    refine ⟨m.a,hm.1,?_,by grind,?_,?_⟩
    · unfold valid hide at hr; dsimp at hr; grind
    · have := hm.2.1; grind
    · rw [he.2] at hn
      have h1 : d*(total x - total m) = d*total x - d*total m := by grind
      have h2 : d*(total x - m.a) = d*total x - d*m.a := by grind
      grind
  · rintro ⟨u,hu,ha,hw,hj,hn⟩
    let m : Cells := ⟨u,0,0,0⟩
    have he := change x m
    have htot : total m = u := by simp [total,m]; grind
    refine ⟨m,?_,by grind,?_,?_⟩
    · simp [admissible,valid,hide,m]; unfold valid at hx; grind
    · rw [he.1]; simp [m]; grind
    · rw [he.2,htot]; exact hn

theorem uniform (p q r k : Rat) :
    contrast (hide (independent p q r) (independent p q (k*r))) =
      contrast (independent p q ((1-k)*r)) := by
  unfold contrast hide independent
  dsimp
  grind

def truth := independent (1/2) (3/10) (3/5)
def selective : Cells := ⟨truth.a,0,0,truth.e⟩
theorem original :
    admissible truth selective ∧ 75 * contrast truth = -9 ∧
    75 * contrast (hide truth selective) = 27/4 ∧
    75 * contrast (independent (1/2) (3/10) (total (hide truth selective))) = -9/2 ∧
    flip truth selective (1/5) (1/125) := by
  unfold admissible valid flip
  decide +kernel

theorem frontier (x : Cells) (d t w : Rat) (hx : valid x) (hd : 0 < d)
    (h : 0 ≤ t - contrast x) :
    (∃ m, admissible x m ∧ total m ≤ w ∧ flip x m d t) ↔
    t - contrast x < w ∧ t - contrast x < x.a ∧
    t - contrast x < total x - t / d := by
  rw [sharp x d t w hx hd]
  constructor
  · rintro ⟨u,_,_,_,_,hu⟩
    have hmul : t < (total x - u) * d := by rw [Rat.mul_comm]; exact hu
    have := (Rat.div_lt_iff hd).mpr hmul
    grind
  · rintro ⟨hw,ha,hu⟩
    let v := min w (min x.a (total x - t/d))
    have hv : t - contrast x < v ∧ v ≤ w ∧ v ≤ x.a ∧ v ≤ total x - t/d := by
      unfold v
      grind
    let u := (t - contrast x + v) * (1/2 : Rat)
    have hm : t - contrast x < u ∧ u < v := by unfold u; grind
    refine ⟨u,by grind,by grind,by grind,hm.1,?_⟩
    rw [Rat.mul_comm]
    apply (Rat.div_lt_iff hd).mp
    grind

theorem exactBudget (w : Rat) :
    (∃ m, admissible truth m ∧ total m ≤ w ∧ flip truth m (1/5) (1/125)) ↔
    16/125 < w := by
  rw [frontier truth (1/5) (1/125) w (by unfold valid; decide +kernel)
    (by decide +kernel) (by decide +kernel)]
  have h1 : 1/125 - contrast truth = 16/125 := by decide +kernel
  have h2 : (16/125 : Rat) < truth.a := by decide +kernel
  have h3 : (16/125 : Rat) < total truth - (1/125)/(1/5) := by decide +kernel
  rw [h1]; exact ⟨And.left, fun h => ⟨h,h2,h3⟩⟩

theorem uniformProduct (p q r k : Rat) :
    let y := hide (independent p q r) (independent p q (k*r))
    contrast y = -(p-q) * total y := by
  dsimp
  rw [uniform, (productLaw _ _ _).2, (change _ _).2,
      (productLaw _ _ _).1, (productLaw _ _ _).1]
  grind

theorem indistinguishable :
    let y := hide truth selective
    admissible y ⟨0,0,0,0⟩ ∧ hide y ⟨0,0,0,0⟩ = y ∧
    contrast truth < -(1/125) ∧ (1/125) < contrast y := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · unfold admissible valid; decide +kernel
  · unfold hide; congr 1 <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem targeted :
    let m : Cells := ⟨129/1000,0,0,0⟩
    admissible truth m ∧ flip truth m (1/5) (1/125) ∧
    75 * contrast (hide truth m) = 27/40 ∧
    75 * (-(1/5)) * total (hide truth m) = -1413/200 := by
  dsimp only
  unfold admissible valid flip
  decide +kernel
-- Three simultaneous upper bounds on the improvement in the observed contrast.
def gain (x : Cells) (w : Rat) := min w (min x.a (2*x.a+x.c+x.e-w))

theorem envelope (x m : Cells) (hm : admissible x m) :
    contrast (hide x m) ≤ contrast x + gain x (total m) := by
  unfold admissible valid hide at hm
  dsimp at hm
  simp only [contrast,hide,gain,total]
  grind

theorem attain (x : Cells) (w : Rat) (hx : valid x) (hw : 0 ≤ w) (hr : w ≤ total x) :
    ∃ m, admissible x m ∧ total m = w ∧
      contrast (hide x m) = contrast x + gain x w := by
  unfold valid at hx
  unfold total at hr
  by_cases h : w ≤ x.a
  · refine ⟨⟨w,0,0,0⟩,?_⟩
    simp only [admissible,valid,hide,total,contrast,gain]
    grind
  by_cases i : w ≤ x.a+x.c
  · refine ⟨⟨x.a,0,w-x.a,0⟩,?_⟩
    simp only [admissible,valid,hide,total,contrast,gain]
    grind
  by_cases j : w ≤ x.a+x.c+x.e
  · refine ⟨⟨x.a,0,x.c,w-x.a-x.c⟩,?_⟩
    simp only [admissible,valid,hide,total,contrast,gain]
    grind
  · refine ⟨⟨x.a,w-x.a-x.c-x.e,x.c,x.e⟩,?_⟩
    simp only [admissible,valid,hide,total,contrast,gain]
    grind

theorem fixedMass (x : Cells) (w d t : Rat) (hx : valid x) (hw : 0 ≤ w) (hr : w ≤ total x) :
    (∃ m, admissible x m ∧ total m = w ∧ flip x m d t) ↔
    t < contrast x + gain x w ∧ t < d*(total x-w) := by
  constructor
  · rintro ⟨m,hm,he,hj,hn⟩
    have hu := envelope x m hm
    rw [he] at hu
    rw [(change x m).2,he] at hn
    exact ⟨by grind,hn⟩
  · rintro ⟨hj,hn⟩
    obtain ⟨m,hm,he,hu⟩ := attain x w hx hw hr
    refine ⟨m,hm,he,?_,?_⟩
    · rw [hu]; exact hj
    · rw [(change x m).2,he]; exact hn

theorem strictWindow (w : Rat) (hw : 0 ≤ w) (hr : w ≤ total truth) :
    (∃ m, admissible truth m ∧ total m = w ∧ flip truth m (1/5) (1/125)) ↔
    16/125 < w ∧ w < 14/25 := by
  rw [fixedMass truth w (1/5) (1/125) (by unfold valid; decide +kernel) hw hr]
  have h1 : contrast truth = -3/25 := by decide +kernel
  have h2 : truth.a = 21/100 := by decide +kernel
  have h3 : truth.c = 21/100 := by decide +kernel
  have h4 : truth.e = 9/100 := by decide +kernel
  have h5 : total truth = 3/5 := by decide +kernel
  unfold gain
  rw [h1,h2,h3,h4,h5]
  grind

theorem noUniformFlip (p q r k t : Rat) (ht : 0 ≤ t) :
    ¬ flip (independent p q r) (independent p q (k*r)) (p-q) t := by
  intro hf
  have he := uniformProduct p q r k
  dsimp only at he
  obtain ⟨hj,hn⟩ := hf
  rw [he] at hj
  have hneg (a b : Rat) : (-a)*b = -(a*b) := by grind
  rw [hneg] at hj
  grind

-- k is the conditional probability of hiding an available exporter when X is 1.
def xOnly (k : Rat) : Cells := ⟨k*truth.a,0,0,k*truth.e⟩
theorem restricted (k : Rat) (hk : 0 ≤ k) (hu : k ≤ 1) :
    admissible truth (xOnly k) ∧
    (flip truth (xOnly k) (1/5) (1/125) ↔ 64/105 < k) := by
  have ha : truth.a = 21/100 := by decide +kernel
  have hb : truth.b = 9/100 := by decide +kernel
  have hc : truth.c = 21/100 := by decide +kernel
  have he : truth.e = 9/100 := by decide +kernel
  simp only [admissible,valid,flip,total,contrast,hide,xOnly,ha,hb,hc,he]
  grind

-- Fix the observed available mass in all four cells and the true overall availability.
-- X,Y have joint masses .35,.15,.35,.15. No false positive availability reports.
def consistent (x : Cells) : Prop :=
  0 ≤ x.a ∧ x.a ≤ 35/100 ∧ 9/100 ≤ x.b ∧ x.b ≤ 15/100 ∧
  21/100 ≤ x.c ∧ x.c ≤ 35/100 ∧ 0 ≤ x.e ∧ x.e ≤ 15/100 ∧
  total x = 3/5

theorem sameReports (x : Cells) (h : consistent x) :
    ∃ m, admissible x m ∧ hide x m = hide truth selective ∧ total m = 3/10 := by
  let m : Cells := ⟨x.a,x.b-9/100,x.c-21/100,x.e⟩
  have he : hide truth selective = Cells.mk 0 (9/100) (21/100) 0 := by
    unfold hide; congr 1 <;> decide +kernel
  have eq : hide x m = hide truth selective := by
    rw [he]; unfold hide; congr 1 <;> dsimp [m] <;> grind
  refine ⟨m,?_,eq,?_⟩
  · unfold admissible
    rw [eq,he]; simp only [valid,m]; unfold consistent at h; grind
  · unfold consistent total at h
    simp only [total,m]; grind

theorem identifiedSet (z : Rat) :
    (∃ x, consistent x ∧ 75 * contrast x = z) ↔ -63/4 ≤ z ∧ z ≤ 45/4 := by
  constructor
  · rintro ⟨x,h,e⟩
    unfold consistent total at h
    unfold contrast at e
    grind
  · rintro ⟨hl,hu⟩
    let a := (45/4 - z) * (1/90)
    let b := 9/100 + (z+63/4) * (1/450)
    let v := (3/5-a-b-21/100) * (1/2)
    refine ⟨⟨a,b,21/100+v,v⟩,?_⟩
    simp only [consistent,total,contrast,a,b,v]
    grind

def halfMask (x : Cells) : Cells := ⟨x.a*(1/2),0,0,0⟩
def applyHalf (x : Cells) := hide x (halfMask x)
def dependent : Cells := ⟨26/100,15/100,10/100,9/100⟩

theorem pairedShift (x y : Cells) :
    contrast (applyHalf x) - contrast (applyHalf y) =
      contrast x - contrast y + (x.a-y.a)*(1/2) := by
  simp only [applyHalf,halfMask,contrast,hide]
  grind

theorem pairedFailure :
    total dependent = total truth ∧
    dependent.a ≤ 35/100 ∧ dependent.b ≤ 15/100 ∧
    dependent.c ≤ 35/100 ∧ dependent.e ≤ 15/100 ∧
    admissible dependent (halfMask dependent) ∧ admissible truth (halfMask truth) ∧
    75*contrast dependent = -33/4 ∧ 75*contrast truth = -9 ∧
    75*contrast (applyHalf dependent) = 3/2 ∧
    75*contrast (applyHalf truth) = -9/8 := by
  unfold admissible valid
  decide +kernel
end Reversal

namespace Reversal
-- Each date adds a block with baseline loss w. A single selected corridor
-- can charge storage for that block. The other cannot.
theorem nextBlock (a b u w : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a+b = u)
    (h : 2*u ≤ w) (hp : 0 < u) :
    100*((b+w)-a) > u+w ∧ 100*((a+w)-b) > u+w := by grind

-- The smaller loss at one date must catch up with the previous larger
-- loss before it can overtake it by a full relative margin.
theorem growthStep (a c d v : Rat) (h : a ≤ c) (g : d ≤ v)
    (hm : v < 100*(d-c)) :
    100*a < 99*d := by grind

theorem growthPath (peak : Nat → Rat)
    (n : Nat) (step : ∀ i, i < n → 100*peak i < 99*peak (i+1)) :
    (100:Rat)^n * peak 0 ≤ (99:Rat)^n * peak n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := step n (by omega)
    have prev := ih (fun i hi => step i (by omega))
    have pos : 0 < (99:Rat)^n := by
      clear ih h prev step
      induction n with
      | zero => decide
      | succ k hk => rw [Rat.pow_succ]; exact Rat.mul_pos hk (by decide)
    have hp := Rat.mul_lt_mul_of_pos_left h pos
    rw [Rat.pow_succ, Rat.pow_succ]
    grind

-- Single monotone threshold oracle. A query at i asks whether return ≤ i.
def answersSame (q : Nat → Prop) (i j : Nat) : Prop :=
  ∀ k, q k → (i ≤ k ↔ j ≤ k)
def enough (label : Nat → Nat) (q : Nat → Prop) (N : Nat) : Prop :=
  ∀ i j, i ≤ N → j ≤ N → answersSame q i j → label i = label j

theorem boundaryQueries (label : Nat → Nat) (q : Nat → Prop) (N : Nat) :
    enough label q N ↔ ∀ i, i < N → label i ≠ label (i+1) → q i := by
  constructor
  · intro h i hi hne
    apply Classical.byContradiction
    intro hn
    apply hne
    apply h i (i+1) (by omega) (by omega)
    intro k hk
    have hki : k ≠ i := by intro he; subst k; contradiction
    omega
  · intro h
    have aux : ∀ i j, i ≤ j → j ≤ N → answersSame q i j → label i = label j := by
      intro i j
      induction j with
      | zero => intro hi _ _; rw [show i = 0 by omega]
      | succ j ih =>
        intro hi hj hs
        by_cases ht : i ≤ j
        · have no : ¬q j := by
            intro hq
            have := (hs j hq).mp ht
            omega
          have he : label j = label (j+1) := by
            apply Classical.byContradiction
            exact fun ne => no (h j (by omega) ne)
          have prev : answersSame q i j := by
            intro k hk
            have := hs k hk
            omega
          exact (ih ht (by omega) prev).trans he
        · rw [show i = j+1 by omega]
    intro i j hi hj hs
    by_cases hle : i ≤ j
    · exact aux i j hle hj hs
    · exact (aux j i (by omega) hi (fun k hk => (hs k hk).symm)).symm

-- An ordered decision tree on a compressed list of nonempty label runs.
-- The split is a timestamp between the left and right contiguous sublists.
inductive Search : Nat → Nat → Prop where
  | leaf (h n : Nat) (small : n ≤ 1) : Search h n
  | split {h a b : Nat} : Search h a → Search h b → Search (h+1) (a+b)

theorem depthCapacity (h n : Nat) : Search h n ↔ n ≤ 2^h := by
  constructor
  · intro t
    induction t with
    | leaf h n hn => exact Nat.le_trans hn (Nat.pow_pos (by decide))
    | split l r il ir => rw [Nat.pow_succ]; omega
  · induction h generalizing n with
    | zero => intro hn; exact Search.leaf _ _ hn
    | succ h ih =>
      rw [Nat.pow_succ]
      intro hn
      have one := ih (n/2) (by omega)
      have two := ih (n-n/2) (by omega)
      have both := Search.split one two
      rwa [show n/2+(n-n/2)=n by omega] at both

-- Generic transfer from paired dispatch sensitivity, not a graph encoding.
theorem transportBound (a b c d w : Rat)
    (ha : 0 ≤ c-a ∧ c-a ≤ w) (hb : 0 ≤ d-b ∧ d-b ≤ w) :
    -w ≤ (c-d)-(a-b) ∧ (c-d)-(a-b) ≤ w := by grind

-- DC reduction. Each of 2k two-edge paths has phase drop x+y.
def served (k x y : Rat) := k*(x+y)+y
theorem dcCap (k x y u : Rat) (hk : 0 ≤ k) (hx : x ≤ 1) (hc : y-x ≤ u) :
    served k x y ≤ 2*k+1+(k+1)*u := by
  have h := Rat.mul_le_mul_of_nonneg_left (show x+y ≤ 2+u by grind) hk
  unfold served
  grind

theorem dcWitness (k : Rat) (hk : 0 ≤ k) :
    served k 1 2 = 3*k+2 ∧ served k 1 1 = 2*k+1 ∧
    (3*k+2)-served k 1 1 = k+1 ∧
    ∃ t : Rat, 1 ≤ t ∧ t ≤ 2 ∧ served k t t = 3*k+2 := by
  have hden : 0 < 2*k+1 := by grind
  let t := (3*k+2)/(2*k+1)
  have lo : 1 ≤ t := by
    have : 1 < t := by unfold t; apply (Rat.lt_div_iff hden).mpr; grind
    grind
  have hi : t ≤ 2 := by
    apply Classical.byContradiction; intro hn
    have hp : 2 < t := by grind
    have := (Rat.lt_div_iff hden).mp hp
    grind
  have eq : t * (2*k+1) = 3*k+2 := by
    unfold t
    exact Rat.div_mul_cancel (by grind)
  refine ⟨?_,?_,?_,t,lo,hi,?_⟩ <;> unfold served <;> grind

theorem harmonic (a m b : Rat) (h : a-m = m-b) :
    2*(a-m) = a-b := by grind

theorem dcGap (k : Rat) (hk : 0 ≤ k) :
    (∀ x y : Rat, x ≤ 1 → y-x ≤ 0 → (3*k+2)-served k x y ≥ k+1) ∧
    (3*k+2)-served k 1 1 = k+1 ∧
    ∃ t : Rat, 1 ≤ t ∧ t ≤ 2 ∧ served k t t = 3*k+2 := by
  refine ⟨?_,(dcWitness k hk).2.2⟩
  intro x y hx hy
  have := dcCap k x y 0 hk hx hy
  grind

-- front and back denote the two losses in a frame swapping labels each day.
-- The next new loss is charged to the previously better grid.
def pair : Nat → Rat × Rat
  | 0 => (1,0)
  | n+1 => let (a,b) := pair n; (b + 2*(a+b),a)

theorem alternating (n : Nat) :
    0 ≤ (pair n).2 ∧ (pair n).1 + (pair n).2 = (3:Rat)^n ∧
    (3:Rat)^n < 100*((pair n).1-(pair n).2) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have h := Rat.pow_succ (3:Rat) n
    simp only [pair]
    grind

-- Coupled error of two designs after a shared observation change.
theorem sharedShift (a b c d u v : Rat)
    (h : c-a = u) (g : d-b = v) :
    (c-d)-(a-b) = u-v := by grind

end Reversal
namespace Reversal
-- Second hour. At B reference, the A generator injects x+k(x+y).
def injectA (k x y : Rat) := x+k*(x+y)
theorem hourTwoBound (k x y : Rat) (hk : 0 ≤ k)
    (hy : y ≤ 2) (ha : injectA k x y ≤ 2*k) :
    served k x y ≤ 2*k+2 := by
  by_cases h : 0 ≤ x
  · unfold served; unfold injectA at ha; grind
  · have h1 := Rat.mul_le_mul_of_nonneg_left (show x+y ≤ 2 by grind) hk
    unfold served; grind

theorem hourTwoWitness (k : Rat) (hk : 1 ≤ k) :
    served k 0 2 = 2*k+2 ∧ injectA k 0 2 = 2*k ∧
    served k (-1) 3 = 2*k+3 ∧ injectA k (-1) 3 = 2*k-1 ∧
    0 ≤ injectA k (-1) 3 ∧ injectA k (-1) 3 ≤ 2*k := by
  unfold served injectA; grind

theorem strictDC (k : Rat) (hk : 1 ≤ k) :
    let before := 1 - (0:Rat)
    let after := 1 - (k+1)
    100*before > 1 ∧ 100*after < -(k+2) ∧ before-after = k+1 := by
  dsimp; grind

-- A validation error on a shared flow history can alter the signed
-- materiality margin by at most 101 times the uncertainty at scale 100.
theorem flowMargin (a b c d e f w : Rat)
    (ha : 0 ≤ c-a ∧ c-a ≤ w) (hb : 0 ≤ d-b ∧ d-b ≤ w)
    (he : 0 ≤ f-e ∧ f-e ≤ w) :
    let shift := (100*(c-d)-f) - (100*(a-b)-e)
    (-101*w) ≤ shift ∧ shift ≤ 100*w := by dsimp; grind

-- Exactly one truthful timestamp can separate two adjacent dates.
theorem uniqueSeparator (i k : Nat) :
    ¬(i ≤ k ↔ i+1 ≤ k) ↔ k=i := by omega

-- Aggregate recovery audits for the single-hour benchmark still leave
-- one decision-relevant signed mass to check.
theorem auditBand (h : Rat) :
    ((3/5 : Rat) < 27/4-75*h ↔ h < 41/500) ∧
    (27/4-75*h < -(3/5 : Rat) ↔ 49/500 < h) := by grind
end Reversal

namespace Reversal
-- Max-flow cut capacity is a fixed term plus at most w additional
-- source capacity for each cut. Two optimal cuts need not be the same.
theorem cutChange {I : Type} (f g : I → Rat) (i j : I) (w : Rat)
    (fi : ∀ k, f i ≤ f k) (gj : ∀ k, g j ≤ g k)
    (inc : ∀ k, f k ≤ g k ∧ g k ≤ f k+w) :
    0 ≤ g j - f i ∧ g j - f i ≤ w := by
  have a := fi j
  have b := gj i
  have c := inc i
  have d := inc j
  grind

-- Potential reconstruction along a rooted tree with positive susceptance.
theorem radialEdge (theta flow b : Rat) (hb : 0 < b) :
    ∃ child : Rat, b*(theta-child) = flow := by
  refine ⟨theta-flow/b,?_⟩
  have eq : flow/b*b = flow := Rat.div_mul_cancel (by grind)
  grind

-- At most e errors in each response vector allow confusion exactly
-- when a split of the differing answers fits both error budgets.
theorem answerErrors (m e : Nat) :
    (∃ a b : Nat, a+b=m ∧ a ≤ e ∧ b ≤ e) ↔ m ≤ 2*e := by
  constructor
  · rintro ⟨a,b,hm,ha,hb⟩; omega
  · intro h; exact ⟨m/2,m-m/2,by omega,by omega,by omega⟩
end Reversal

namespace Reversal
-- One quarter each for the sites {alternating, A-only} and true offline
-- duration {0,1}. Report k offline days on the alternating site path.
def joint (z : Rat) := (2*z-1)*(1/4)
def baseLoss (u : Rat) := (2*u+1)*(1/4)
def productScore (z u : Rat) := (z-u-1)*(1/4)


-- Magnitudes alternate by the recurrence z' = z - 2u on a positive step,
-- or z' = z + 2u on a negative step. Positive ratios may exceed 1/3.
theorem blockBounds (n : Nat) :
    let a := (pair n).1
    let b := (pair n).2
    1 ≤ a+b ∧ 0 ≤ b ∧ a+b ≤ 3*(a-b) ∧
    (n=0 ∨ (3 ≤ a+b ∧ 3*(a-b) ≤ 2*(a+b))) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    dsimp only at ih
    simp only [pair]
    grind

theorem combined (n : Nat) :
    let u := (pair n).1+(pair n).2
    let z := if n%2=0 then (pair n).2-(pair n).1 else (pair n).1-(pair n).2
    100*productScore z u < -baseLoss u ∧
    (if n%2=0 then 100*joint z < -baseLoss u else baseLoss u < 100*joint z) := by
  have hb := blockBounds n
  dsimp only at hb
  dsimp only [productScore, joint, baseLoss]
  by_cases he : n%2=0
  · simp only [he, ite_true]; grind
  · have hn : n ≠ 0 := by omega
    simp only [he, ite_false]; grind
end Reversal

namespace Reversal
-- Independent backup indicators, each fair, and an independent local outage
-- of one day with probability 1/4. Only the alternating pair is misrecorded.
theorem independentPaths (n : Nat) :
    let u := (pair n).1+(pair n).2
    let z := if n%2=0 then (pair n).2-(pair n).1 else (pair n).1-(pair n).2
    let b := 4*u+3
    let j := 4*z-3
    let p := 2*(z-u)-3
    100*p < -b ∧ (if n%2=0 then 100*j < -b else b < 100*j) := by
  have hb := blockBounds n
  dsimp only at hb ⊢
  by_cases he : n%2=0
  · simp only [he,ite_true]; grind
  · have hn : n ≠ 0 := by omega
    simp only [he,ite_false]; grind
end Reversal

namespace Reversal
-- The mild family accumulates baseline loss u and the magnitude m of
-- the alternating-site contrast. Every new peak is 2.1 m.
def mild : Nat → Rat × Rat
  | 0 => (1,1)
  | n+1 => let (u,m) := mild n; (u+(21/10)*m,(11/10)*m)

theorem mildInvariant (n : Nat) :
    let u := (mild n).1
    let m := (mild n).2
    1 ≤ m ∧ 21*m = u+20 ∧ (n=0 ∨ 31/10 ≤ u) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    dsimp only at ih
    simp only [mild]
    grind

theorem mildFlip (n : Nat) :
    let u := (mild n).1
    let m := (mild n).2
    let z := if n%2=0 then -m else m
    let b := 4*u+3
    let j := 4*z-3
    let p := 2*(z-u)-3
    100*p < -b ∧ (if n%2=0 then 100*j < -b else b < 100*j) := by
  have hb := mildInvariant n
  dsimp only at hb ⊢
  by_cases he : n%2=0
  · simp only [he,ite_true]; grind
  · have hn : n ≠ 0 := by omega
    simp only [he,ite_false]; grind

-- The physical hypothesis in the proof is a signed newly exposed peak.
theorem mildStep (m : Rat) : (21/10)*m - m = (11/10)*m := by grind

-- Explicit summation bridge for the law of entire backup trajectories.
-- The two independent backup choices each have probability one half.
-- If a site is eligible only on odd or even days it covers o or e.
theorem pathSum (o e : Rat) :
    let z := e-o
    let u := o+e
    -- In the joint table only the odd/even pairing has the extended outage.
    let j := (1/4)*z + (3/4)*(1/4)*(-1)
    -- Under the product, the conditional mean across backup choices
    -- at duration k averages four contrasts.
    let p := (1/4)*((z + (-o) + (e-u) + (-u))*(1/4)) + (3/16)*(-1)
    let b := (1/4)*u + 3/16
    16*j = 4*z-3 ∧ 16*p = 2*(z-u)-3 ∧ 16*b = 4*u+3 := by
  dsimp only; grind
end Reversal

namespace Reversal
-- Ladder harmonic test potentials. Index zero is the left end.
def ladder : Nat → Rat × Rat
  | 0 => (1,0)
  | n+1 => let (h,d) := ladder n; (3*h+d,2*h+d)

theorem harmonicStep (n : Nat) :
    (ladder (n+1)).1 = 3*(ladder n).1+(ladder n).2 ∧
    (ladder (n+1)).2 = (ladder (n+1)).1-(ladder n).1 ∧
    (ladder (n+2)).1 = 4*(ladder (n+1)).1-(ladder n).1 := by
  simp only [ladder]; grind

theorem ladderGrowth (n : Nat) :
    (3:Rat)^n ≤ (ladder n).1 ∧ 1 ≤ (ladder n).1 ∧ 0 ≤ (ladder n).2 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    simp only [ladder, Rat.pow_succ]
    grind

def limit (n : Nat) := (ladder n).1+(ladder n).2*(1/2)
def swing (n : Nat) := ((ladder n).1+1)*(1/2)

theorem ladderSize (n : Nat) :
    (3:Rat)^n+1 ≤ 2*swing n ∧ 1 ≤ swing n ∧ swing n ≤ limit n := by
  have := ladderGrowth n
  unfold swing limit; grind

-- The reduced constraint follows by testing nodal balance against
-- the harmonic potentials. This assumes the reduction explicitly.
theorem ladderBound (n : Nat) (p q f : Rat)
    (identity : p-(swing n-1)*q = limit n*f) (hf : f ≤ 1) (hq : q ≤ 0) :
    limit n+swing n-(p+q) ≥ swing n := by
  have hs := ladderSize n
  have h1 := Rat.mul_le_mul_of_nonneg_left hf (show 0 ≤ limit n by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_left hq (show 0 ≤ swing n-1 by grind)
  grind

theorem ladderDispatch (n : Nat) :
    let m := limit n
    let s := swing n
    (m+s-1)-(s-1)*1=m ∧ m+s ≤ 2*m ∧ m+s-m=s := by
  have := ladderSize n
  dsimp; grind

theorem ladderStrict (n : Nat) :
    let s := swing (n+1)
    100*(1-s) < -(1+s) ∧ 1-(1-s) = s := by
  have h := ladderGrowth n
  simp only [swing, ladder]
  grind

theorem sixteenBuses : swing 7 = 3977 ∧ limit 7 = 10864 := by decide +kernel
end Reversal

namespace Reversal
-- s is the first-hour loss with Q unavailable. p is its outage probability.
def reportScore (s p : Rat) : Rat := (p*1 + (1-p)*1) - (p*s + (1-p)*0)
def reportBase (s p : Rat) : Rat := p*(1+s)+(1-p)*1

theorem expectedContrast (s p : Rat) :
    reportScore s p = 1 - s*p ∧ reportBase s p = 1 + s*p := by
  unfold reportScore reportBase
  grind

theorem correctionWidth (s p w : Rat) :
    reportScore s (p-w) - reportScore s p = s*w ∧
    reportBase s p - reportBase s (p-w) = s*w := by
  unfold reportScore reportBase
  grind

theorem decisionBand (s p : Rat) :
    (100*reportScore s p < -reportBase s p ↔ 101 < 99*(s*p)) ∧
    (reportBase s p < 100*reportScore s p ↔ 101*(s*p) < 99) := by
  rw [(expectedContrast s p).1, (expectedContrast s p).2]
  grind

-- t = mass of recorded outages. False outage mass w is hidden availability.
theorem commonReport (t w : Rat) (ht : t ≤ 1) (hw : 0 ≤ w) (h : w ≤ t) :
    0 ≤ t ∧ 0 ≤ t-w ∧ 0 ≤ 1-t ∧ (t-w)+w=t ∧ (t-w)+w+(1-t)=1 ∧
    (1-t)+w=1-(t-w) := by
  grind

theorem oppositeWorlds (s t : Rat) (h : s*t=2) :
    reportScore s t = -1 ∧ reportBase s t = 3 ∧
    reportScore s (t-t) = 1 ∧ reportBase s (t-t) = 1 ∧
    100*reportScore s t < -reportBase s t ∧
    reportBase s (t-t) < 100*reportScore s (t-t) := by
  rw [(expectedContrast s t).1, (expectedContrast s t).2,
      (expectedContrast s (t-t)).1, (expectedContrast s (t-t)).2]
  grind

theorem leafExample :
    let t : Rat := 2/3977
    0 < t ∧ t < 1/1000 ∧ swing 7 * t = 2 ∧
    reportScore (swing 7) t = -1 ∧ reportScore (swing 7) 0 = 1 := by
  decide +kernel
end Reversal

namespace Reversal
-- At constant baseline normalize 1 percent to one. Count the initial gap.
def countGaps : Nat → Rat
  | 0 => 1
  | n+1 => countGaps n + 1

theorem switchBudget (M : Nat → Rat) (n : Nat) (h0 : 1 < M 0)
    (step : ∀ i, i < n → M i + 1 < M (i+1)) :
    countGaps n < M n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have prev := ih (fun i hi => step i (by omega))
    have last := step n (by omega)
    rw [countGaps]
    grind

theorem switchCeiling (M : Nat → Rat) (n : Nat) (h0 : 1 < M 0)
    (step : ∀ i, i < n → M i + 1 < M (i+1))
    (cap : ∀ i, i ≤ n → M i ≤ 100) : n ≤ 98 := by
  by_cases h : 99 ≤ n
  · have hb := switchBudget M 99 h0 (fun i hi => step i (by omega))
    have he : countGaps 99 = 100 := by decide +kernel
    rw [he] at hb
    have hc := cap 99 h
    grind
  · omega
end Reversal
