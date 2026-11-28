module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Constantin–Houston-Edwards–Kaplan, arXiv:1509.06077v1, Conjecture 8.1.
Horizontal boundary labels are indexed starting at zero. -/

@[expose] public section

namespace SemigroupDensity

open Multiset Finset Filter
open scoped Topology

/-- The step starting at horizontal coordinate j, after traversing the rows
of widths at most j. Includes the infinite horizontal continuation. -/
def label {n : ℕ} (p : Nat.Partition n) (j : ℕ) : ℕ :=
  j + p.parts.countP (· ≤ j)

def profile {n : ℕ} (p : Nat.Partition n) : Set ℕ := Set.range (label p)

def Closed {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ x ∈ profile p, ∀ y ∈ profile p, x + y ∈ profile p

private theorem label_one {n : ℕ} (p : Nat.Partition n) :
    label p 1 = 1 + p.parts.count 1 := by
  unfold label
  congr 1
  rw [Multiset.count_eq_card_filter_eq, Multiset.countP_eq_card_filter]
  congr 1
  apply Multiset.filter_congr
  intro a ha
  have := p.parts_pos ha
  omega

/-- The profile contains twice its first positive horizontal label. -/
def Doubles {n : ℕ} (p : Nat.Partition n) : Prop := 2 * label p 1 ∈ profile p

theorem Closed.doubles {n : ℕ} {p : Nat.Partition n} (h : Closed p) : Doubles p := by
  simpa [Doubles, two_mul] using h _ ⟨1,rfl⟩ _ ⟨1,rfl⟩

theorem label_strictMono {n : ℕ} (p : Nat.Partition n) : StrictMono (label p) := by
  intro i j hij
  have h := p.parts.monotone_filter_right (p := (· ≤ i)) (q := (· ≤ j))
    (fun _ h => h.trans hij.le)
  unfold label
  simp only [Multiset.countP_eq_card_filter]
  exact Nat.add_lt_add_of_lt_of_le hij (Multiset.card_le_card h)

private theorem witness {n : ℕ} (p : Nat.Partition n) (hp : Doubles p) :
    ∃ j, 2 ≤ j ∧ label p j = 2 * (1 + p.parts.count 1) := by
  obtain ⟨j, hj⟩ := hp
  rw [label_one] at hj
  refine ⟨j, ?_, by omega⟩
  by_contra! h
  have hzero : p.parts.countP (· ≤ 0) = 0 := by
    apply Nat.eq_zero_of_not_pos
    rw [Multiset.countP_pos]
    exact fun ⟨a,ha,h⟩ => (not_le_of_gt (p.parts_pos ha)) h
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · unfold label at hj
    omega
  · rw [label_one] at hj
    omega

private def shift (j a : ℕ) : Option ℕ :=
  if a = 1 ∨ a = j then none else some (if a < j then a + 1 else a)

private def core (j : ℕ) (M : Multiset ℕ) := M.filterMap (shift j)

private def undo (j a : ℕ) := if a ≤ j then a - 1 else a

private theorem core_big {j : ℕ} {M : Multiset ℕ} (hj : 2 ≤ j)
    (hm : ∀ a ∈ M, 0 < a) : ∀ a ∈ core j M, 3 ≤ a := by
  intro a ha
  obtain ⟨x,hx,h⟩ := (Multiset.mem_filterMap _ _).mp ha
  have := hm x hx
  unfold shift at h
  split at h
  · simp at h
  · rename_i hn
    split at h <;> simp at h <;> omega

private theorem mass (j : ℕ) (hj : 2 ≤ j) (M : Multiset ℕ) (hm : ∀ a ∈ M, 0 < a) :
    (core j M).sum + (j+1)*M.count j + 2*M.count 1 =
      M.sum + M.countP (· ≤ j) := by
  induction M using Multiset.induction_on with
  | empty => simp [core]
  | cons a M ih =>
    have ha := hm a (by simp)
    specialize ih (fun x hx => hm x (by simp [hx]))
    have hne : j ≠ 1 := by omega
    have hj1 : 1 ≤ j := by omega
    by_cases h1 : a = 1
    · subst a
      simp [core, shift, hne, hj1] at ih ⊢
      omega
    by_cases he : a = j
    · subst a
      simp [core, shift, hne, Ne.symm hne, Nat.mul_add] at ih ⊢
      omega
    by_cases hl : a < j
    · simp [core, shift, h1, he, Ne.symm h1, Ne.symm he, hl, hl.le] at ih ⊢
      omega
    · have hle : ¬a ≤ j := by omega
      simp [core, shift, h1, he, Ne.symm h1, Ne.symm he, hl, hle] at ih ⊢
      omega

private theorem restore (j : ℕ) (hj : 2 ≤ j) (M : Multiset ℕ) (hm : ∀ a ∈ M, 0 < a) :
    (core j M).map (undo j) + replicate (M.count j) j + replicate (M.count 1) 1 = M := by
  induction M using Multiset.induction_on with
  | empty => simp [core]
  | cons a M ih =>
    have ha := hm a (by simp)
    specialize ih (fun x hx => hm x (by simp [hx]))
    have hne : j ≠ 1 := by omega
    by_cases h1 : a = 1
    · subst a
      simpa [core, shift, hne, Multiset.count_cons, Multiset.replicate_succ,
        Multiset.add_cons] using congrArg (Multiset.cons 1) ih
    by_cases he : a = j
    · subst a
      simpa [core, shift, hne, Ne.symm hne, Multiset.count_cons, Multiset.replicate_succ,
        Multiset.cons_add, Multiset.add_cons] using congrArg (Multiset.cons j) ih
    by_cases hl : a < j
    · have hle : a+1 ≤ j := by omega
      simpa [core, shift, undo, h1, he, Ne.symm h1, Ne.symm he, hl, hle,
        Multiset.count_cons, Multiset.cons_add] using congrArg (Multiset.cons a) ih
    · have hle : ¬a ≤ j := by omega
      simpa [core, shift, undo, h1, he, Ne.symm h1, Ne.symm he, hl, hle,
        Multiset.count_cons, Multiset.cons_add] using congrArg (Multiset.cons a) ih

/-- A residual partition and an ordered factorization of its missing weight. -/
structure DoublingCode (n : ℕ) where
  tail : Multiset ℕ
  large : ∀ a ∈ tail, 3 ≤ a
  d : ℕ
  u : ℕ
  hd : 3 ≤ d
  hu : 0 < u
  weight : tail.sum + d*u = n+3

private noncomputable def encodeDouble {n : ℕ} (p : {p : Nat.Partition n // Doubles p}) : DoublingCode n := by
  let j := Classical.choose (witness p.val p.property)
  obtain ⟨hj,hx⟩ := Classical.choose_spec (witness p.val p.property)
  change 2 ≤ j at hj
  change j + p.val.parts.countP (· ≤ j) = _ at hx
  have hm : ∀ a ∈ p.val.parts, 0 < a := fun _ ha => p.val.parts_pos ha
  refine ⟨core j p.val.parts, core_big hj hm, j+1, p.val.parts.count j + 1,
    by omega, by omega, ?_⟩
  have h := mass j hj p.val.parts hm
  rw [p.val.parts_sum] at h
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem encodeDouble_inj (n : ℕ) : Function.Injective (encodeDouble (n := n)) := by
  intro p q h
  let j := Classical.choose (witness p.val p.property)
  let k := Classical.choose (witness q.val q.property)
  have hj : 2 ≤ j := (Classical.choose_spec (witness p.val p.property)).1
  have hk : 2 ≤ k := (Classical.choose_spec (witness q.val q.property)).1
  have hd : j+1 = k+1 := congrArg DoublingCode.d h
  have htail : core j p.val.parts = core k q.val.parts := congrArg DoublingCode.tail h
  have hu : p.val.parts.count j + 1 = q.val.parts.count k + 1 := congrArg DoublingCode.u h
  have hr := restore j hj p.val.parts (fun _ ha => p.val.parts_pos ha)
  have hs := restore k hk q.val.parts (fun _ ha => q.val.parts_pos ha)
  rw [show k = j by omega] at htail hu hs
  rw [htail, show p.val.parts.count j = q.val.parts.count j by omega] at hr
  have a := congrArg Multiset.sum hr
  have b := congrArg Multiset.sum hs
  simp [p.val.parts_sum, q.val.parts_sum] at a b
  rw [show p.val.parts.count 1 = q.val.parts.count 1 by omega] at hr
  exact Subtype.ext (Nat.Partition.ext (hr.symm.trans hs))


private theorem code_ext {n : ℕ} {a b : DoublingCode n} (h : a.tail = b.tail)
    (hd : a.d = b.d) (hu : a.u = b.u) : a = b := by
  cases a; cases b; simp_all

private theorem undo_properties {j a : ℕ} (ha : 3 ≤ a) :
    2 ≤ undo j a ∧ undo j a ≠ j ∧ shift j (undo j a) = some a := by
  by_cases h : a ≤ j
  · have hlt : a-1 < j := by omega
    simp [undo, h, shift, hlt, hlt.ne, show a-1 ≠ 1 by omega]
    omega
  · simp [undo, h, shift, show a ≠ 1 by omega, show a ≠ j by omega,
      show ¬a < j by omega]
    omega

private theorem core_undo (j : ℕ) (M : Multiset ℕ) (big : ∀ a ∈ M, 3 ≤ a) :
    core j (M.map (undo j)) = M := by
  induction M using Multiset.induction_on with
  | empty => simp [core]
  | cons a S ih =>
    have h := (undo_properties (j := j) (big a (by simp))).2.2
    specialize ih (fun x hx => big x (by simp [hx]))
    simpa [core,h] using congrArg (Multiset.cons a) ih

private theorem core_replicate_none (j a k : ℕ) (h : shift j a = none) :
    core j (replicate k a) = 0 := by
  induction k with
  | zero => simp [core]
  | succ k ih => simpa [core,Multiset.replicate_succ,h] using ih

private theorem encodeDouble_surj (n : ℕ) : Function.Surjective (encodeDouble (n := n)) := by
  intro c
  let j := c.d-1
  have hd := c.hd
  have hu := c.hu
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hje : j+1 = c.d := by dsimp [j]; omega
  let A := c.tail.map (undo j)
  have ha : ∀ a ∈ A, 2 ≤ a ∧ a ≠ j := by
    intro a h
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp h
    have hu := undo_properties (j := j) (c.large b hb)
    exact ⟨hu.1,hu.2.1⟩
  let B := A + replicate (c.u-1) j
  have hb : ∀ a ∈ B, 2 ≤ a := by
    intro a h
    rcases Multiset.mem_add.mp h with h|h
    · exact (ha a h).1
    · simpa [(Multiset.mem_replicate.mp h).2] using hj
  let ones := j-2 + B.countP (· ≤ j)
  let M := B + replicate ones 1
  have pos : ∀ a ∈ M, 0 < a := by
    intro a h
    rcases Multiset.mem_add.mp h with h|h
    · have := hb a h; omega
    · have := (Multiset.mem_replicate.mp h).2; omega
  have hc1 : M.count 1 = ones := by
    have hn : 1 ∉ B := fun h => by have := hb 1 h; omega
    simp [M, Multiset.count_eq_zero_of_notMem hn]
  have hcj : M.count j = c.u-1 := by
    have hn : j ∉ A := fun h => (ha j h).2 rfl
    simp [M,B,Multiset.count_replicate,show 1 ≠ j by omega,Multiset.count_eq_zero_of_notMem hn]
  have hones : (replicate ones 1).countP (· ≤ j) = ones := by
    refine (Multiset.countP_eq_card.mpr ?_).trans (Multiset.card_replicate ones 1)
    intro a h
    have := (Multiset.mem_replicate.mp h).2
    omega
  have equation : j + M.countP (· ≤ j) = 2*(1+M.count 1) := by
    rw [hc1]
    change j + (B + replicate ones 1).countP (· ≤ j) = _
    rw [Multiset.countP_add, hones]
    dsimp [ones]
    omega
  have hcore : core j M = c.tail := by
    have hA := core_undo j c.tail c.large
    have h₁ := core_replicate_none j 1 ones (by simp [shift])
    have h₂ := core_replicate_none j j (c.u-1) (by simp [shift])
    simpa only [core,M,B,A,Multiset.filterMap_add,show
      (replicate ones 1).filterMap (shift j) = 0 from h₁,show
      (replicate (c.u-1) j).filterMap (shift j) = 0 from h₂,add_zero] using hA
  have sum : M.sum = n := by
    have hm := mass j hj M pos
    rw [hcore, hcj, hje] at hm
    have eq := c.weight
    have hprod : c.d*(c.u-1) + c.d = c.d*c.u := by
      rw [← Nat.mul_succ, show (c.u-1).succ = c.u by omega]
    omega
  let p : Nat.Partition n := ⟨M, fun h => pos _ h, sum⟩
  have hl : label p j = 2*(1+p.parts.count 1) := equation
  have hdouble : Doubles p := ⟨j, by rwa [label_one]⟩
  let k := Classical.choose (witness p hdouble)
  have hchosen : k = j :=
    (label_strictMono p).injective ((Classical.choose_spec (witness p hdouble)).2.trans hl.symm)
  refine ⟨⟨p,hdouble⟩, code_ext ?_ ?_ ?_⟩
  · change core k M = c.tail
    rwa [hchosen]
  · change k+1 = c.d
    rwa [hchosen]
  · change M.count k + 1 = c.u
    rw [hchosen,hcj]
    omega

/-- The exact bijection of the counting lemma, valid for every size including zero. -/
theorem doubling_bijection (n : ℕ) :
    Nonempty ({p : Nat.Partition n // Doubles p} ≃ DoublingCode n) :=
  ⟨Equiv.ofBijective _ ⟨encodeDouble_inj n, encodeDouble_surj n⟩⟩

/-- Partitions with no parts of size one or two. -/
def LargeParts {n : ℕ} (p : Nat.Partition n) := ∀ a ∈ p.parts, 3 ≤ a

noncomputable def largePartCount (s : ℕ) : ℕ := by
  classical exact Fintype.card {p : Nat.Partition s // LargeParts p}

noncomputable def doublingCount (n : ℕ) : ℕ := by
  classical exact Fintype.card {p : Nat.Partition n // Doubles p}

/-- The positive divisors at least three of a positive integer r. -/
def admissibleDivisors (r : ℕ) := (Finset.range (r+1)).filter (fun d => 3 ≤ d ∧ d ∣ r)

private abbrev Fibres (n : ℕ) := Σ s : Fin (n+1),
  {p : Nat.Partition s.val // LargeParts p} × ↥(admissibleDivisors (n+3-s.val))

private def separate {n : ℕ} (c : DoublingCode n) : Fibres n := by
  have hd := c.hd
  have hu := c.hu
  have w := c.weight
  have hprod : c.d ≤ c.d * c.u := by nlinarith [Nat.mul_le_mul_left c.d hu]
  have hr : n+3-c.tail.sum = c.d*c.u := by omega
  let p : Nat.Partition c.tail.sum := ⟨c.tail, fun h => by have := c.large _ h; omega, rfl⟩
  refine ⟨⟨c.tail.sum, by omega⟩, ⟨p,c.large⟩,c.d,?_⟩
  change c.d ∈ admissibleDivisors (n+3-c.tail.sum)
  simp [admissibleDivisors,hr,hd,show c.d < c.d*c.u+1 by omega]

private def combine {n : ℕ} (z : Fibres n) : DoublingCode n := by
  let r := n+3-z.1.val
  let d := z.2.2.val
  have h : d ∈ admissibleDivisors r := z.2.2.property
  obtain ⟨_,hd,hdiv⟩ := Finset.mem_filter.mp h
  have hs := z.1.isLt
  have hr : 0 < r := by dsimp [r]; omega
  have hx := Nat.mul_div_cancel' hdiv
  refine ⟨z.2.1.val.parts,z.2.1.property,d,r/d,hd,?_,?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd hr hdiv) (by omega)
  · rw [z.2.1.val.parts_sum, hx]
    dsimp [r]; omega

private def fibreEquiv (n : ℕ) : Fibres n ≃ DoublingCode n where
  toFun := combine
  invFun := separate
  left_inv := by
    rintro ⟨⟨s,hs⟩,⟨⟨⟨M,hpos,hsum⟩,hbig⟩,⟨d,hd⟩⟩⟩
    dsimp at hsum
    subst s
    rfl
  right_inv := by
    intro c
    refine code_ext rfl rfl ?_
    change (n+3-c.tail.sum)/c.d = c.u
    have w := c.weight
    rw [show n+3-c.tail.sum = c.u*c.d by rw [Nat.mul_comm]; omega]
    exact Nat.mul_div_cancel _ (by have := c.hd; omega)

/-- Equation (2) of the manuscript, with the outer sum running from zero through n. -/
theorem doubling_convolution (n : ℕ) :
    doublingCount n = ∑ s ∈ Finset.range (n+1),
      largePartCount s * (admissibleDivisors (n+3-s)).card := by
  classical
  obtain ⟨e⟩ := doubling_bijection n
  have h := Fintype.card_congr (e.trans (fibreEquiv n).symm)
  rw [← Fin.sum_univ_eq_sum_range]
  simpa [doublingCount,Fibres,largePartCount] using h

private noncomputable def encode {n : ℕ} (p : {p : Nat.Partition n // Closed p}) : DoublingCode n :=
  encodeDouble ⟨p.val,p.property.doubles⟩

private theorem encode_inj (n : ℕ) : Function.Injective (encode (n := n)) :=
  fun _ _ h => Subtype.ext (congrArg (fun q : {p : Nat.Partition n // Doubles p} => q.val) (encodeDouble_inj n h))

/-- Fill the unused weight with twos and ones. Their multiplicities
are legible because the residual parts are all at least three. -/
private def fill (n : ℕ) (R : Multiset ℕ) (t : ℕ) (big : ∀ a ∈ R, 3 ≤ a)
    (room : R.sum + 2*t ≤ n) : Nat.Partition n where
  parts := R + replicate t 2 + replicate (n - (R.sum + 2*t)) 1
  parts_pos := by
    intro a ha
    simp only [Multiset.mem_add, Multiset.mem_replicate] at ha
    rcases ha with ((h|h)|h)
    · exact lt_of_lt_of_le (by decide : 0 < 3) (big _ h)
    · omega
    · omega
  parts_sum := by simp [Nat.mul_comm t 2]; omega

private def residual {n : ℕ} (v : Nat.Partition n) := v.parts.filter (3 ≤ ·)

private theorem read_fill {n R t big room} :
    residual (fill n R t big room) = R ∧ (fill n R t big room).parts.count 2 = t := by
  have hR : R.filter (3 ≤ ·) = R := Multiset.filter_eq_self.mpr big
  have h₁ (k : ℕ) : (replicate k 1).filter (3 ≤ ·) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro a ha
    have := (Multiset.mem_replicate.mp ha).2
    omega
  have h₂ (k : ℕ) : (replicate k 2).filter (3 ≤ ·) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro a ha
    have := (Multiset.mem_replicate.mp ha).2
    omega
  have hn : 2 ∉ R := fun h => by have := big 2 h; omega
  simp [residual, fill, Multiset.filter_add, hR, h₁, h₂,
    Multiset.count_eq_zero_of_notMem hn, Multiset.count_replicate]

/-- A large residual multiset supplies a block with large total weight:
one large part or a fixed number of equal small parts. -/
private theorem extract_block (H : ℕ) (hH : 0 < H) (M : Multiset ℕ)
    (big : ∀ a ∈ M, 3 ≤ a) (massive : H*H*H < M.sum) :
    ∃ (b : Bool) (e : ℕ) (R : Multiset ℕ),
      M = R + replicate (if b then H else 1) e ∧ H ≤ (if b then H else 1)*e := by
  have remove (e k : ℕ) (h : k ≤ M.count e) :
      ∃ R, M = R + replicate k e :=
    ⟨M - replicate k e, (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp h)).symm⟩
  by_cases h : ∃ e ∈ M, H ≤ e
  · obtain ⟨e,he,hle⟩ := h
    obtain ⟨R,hR⟩ := remove e 1 (Multiset.count_pos.mpr he)
    exact ⟨false,e,R,hR,by simpa using hle⟩
  by_cases h' : ∃ e ∈ M, H ≤ M.count e
  · obtain ⟨e,he,hle⟩ := h'
    obtain ⟨R,hR⟩ := remove e H hle
    exact ⟨true,e,R,hR,by simp; nlinarith [big e he]⟩
  · exfalso
    push Not at h h'
    have hs : M.toFinset ⊆ Finset.range H :=
      fun e he => Finset.mem_range.mpr (h e (Multiset.mem_toFinset.mp he))
    have hcard := Finset.card_le_card hs
    rw [Finset.card_range] at hcard
    have hw : M.sum ≤ H*H*H := by
      rw [Finset.sum_multiset_count]
      calc
        _ ≤ ∑ _ ∈ M.toFinset, H*H := by
          apply Finset.sum_le_sum
          intro e he
          exact Nat.mul_le_mul (h' e (Multiset.mem_toFinset.mp he)).le
            (h e (Multiset.mem_toFinset.mp he)).le
        _ ≤ H*H*H := by simp; nlinarith [Nat.mul_le_mul_right (H*H) hcard]
    omega

private abbrev Tag := Bool × Bool
private abbrev Key := Multiset ℕ × ℕ × ℕ × ℕ

/-- Read the residual partition, both factors and the auxiliary ticket number. -/
private def readKey (n K C H : ℕ) (w : Tag × Nat.Partition n) : Key :=
  let R := residual w.2
  let t := w.2.parts.count 2
  let x := t / K
  let i := t % K
  if w.1.1 then
    let d := x / C
    let u := x % C
    let k := if w.1.2 then H else 1
    let e := (n+3 - d*u - R.sum) / k
    (R + replicate k e, d, u, i)
  else
    let y := (n+3 - R.sum) / x
    if w.1.2 then (R, y, x, i) else (R, x, y, i)

private theorem digits (k x i : ℕ) (hi : i < k) :
    (i + k*x) / k = x ∧ (i + k*x) % k = i := by
  simp [Nat.add_mul_div_left, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi,
    Nat.zero_lt_of_lt hi]

private theorem large_factor (n K C H : ℕ) (hc : C = 4*K+4)
    (R : Multiset ℕ) (hR : ∀ a ∈ R, 3 ≤ a) (x y i : ℕ) (hx : 0 < x)
    (hy : C ≤ y) (hi : i < K) (mass : R.sum + x*y = n+3) (swap : Bool) :
    ∃ w : Tag × Nat.Partition n, readKey n K C H w =
      (R, (if swap then y else x), (if swap then x else y), i) := by
  let t := i + K*x
  have room : R.sum + 2*t ≤ n := by
    dsimp [t]
    nlinarith [Nat.mul_le_mul_left x (show 4*K+4 ≤ y by omega),
      Nat.mul_le_mul_left K (show 1 ≤ x by omega)]
  let v := fill n R t hR room
  have hr := read_fill (n := n) (R := R) (t := t) (big := hR) (room := room)
  change residual v = R ∧ v.parts.count 2 = t at hr
  have ht := digits K x i hi
  have hy' : (n+3-R.sum)/x = y := by
    rw [show n+3-R.sum = y*x by rw [Nat.mul_comm y x]; omega]
    exact Nat.mul_div_cancel _ hx
  refine ⟨((false,swap),v), ?_⟩
  cases swap <;> simp [readKey,hr.1,hr.2,t,ht.1,ht.2,hy']

private def cutoff (K : ℕ) := 4*K+4
private def blockSize (K : ℕ) := 2*(K*(cutoff K)*(cutoff K)+K)+4
private def threshold (K : ℕ) := (blockSize K)^3 + (cutoff K)^2 + 1

private theorem pack_exists {n K : ℕ} (hn : threshold K ≤ n)
    (c : DoublingCode n) (i : Fin K) :
    ∃ w : Tag × Nat.Partition n,
      readKey n K (cutoff K) (blockSize K) w = (c.tail,c.d,c.u,i.val) := by
  let C := cutoff K
  let H := blockSize K
  have hC : C = 4*K+4 := rfl
  have hH : H = 2*(K*C*C+K)+4 := rfl
  have mass := c.weight
  have hd := c.hd
  have hu := c.hu
  by_cases hy : C ≤ c.u
  · exact large_factor n K C H hC c.tail c.large c.d c.u i (by omega) hy i.isLt mass false
  by_cases hx : C ≤ c.d
  · exact large_factor n K C H hC c.tail c.large c.u c.d i hu hx i.isLt
      (by simpa [Nat.mul_comm] using mass) true
  have small := Nat.mul_le_mul (show c.d ≤ C by omega) (show c.u ≤ C by omega)
  have massive : H*H*H < c.tail.sum := by
    change H^3 + C^2 + 1 ≤ n at hn
    simp [pow_succ] at hn
    omega
  obtain ⟨b,e,R,hR,he⟩ := extract_block H (by omega) c.tail c.large massive
  let k := if b then H else 1
  change c.tail = R + replicate k e at hR
  change H ≤ k*e at he
  have hbig : ∀ a ∈ R, 3 ≤ a := by
    intro a ha
    apply c.large
    rw [hR]
    simp [ha]
  have hsum : c.tail.sum = R.sum + k*e := by simp [hR]
  let x := c.u+C*c.d
  let t := i.val+K*x
  have hxc : x ≤ C*C := by
    dsimp [x]
    nlinarith [Nat.mul_le_mul_left C (show c.d+1 ≤ C by omega)]
  have hi := i.isLt
  have room : R.sum + 2*t ≤ n := by
    dsimp [t]
    nlinarith [Nat.mul_le_mul_left K hxc]
  let v := fill n R t hbig room
  have hr := read_fill (n := n) (R := R) (t := t) (big := hbig) (room := room)
  change residual v = R ∧ v.parts.count 2 = t at hr
  have ht := digits K x i hi
  have hdu := digits C c.d c.u (by omega)
  change x/C = c.d ∧ x%C = c.u at hdu
  have hrec : (n+3-c.d*c.u-R.sum)/k = e := by
    rw [show n+3-c.d*c.u-R.sum = e*k by rw [Nat.mul_comm e k]; omega]
    apply Nat.mul_div_cancel
    dsimp [k]; split <;> omega
  refine ⟨((true,b),v), ?_⟩
  simp only [readKey, ite_true, hr.1, hr.2, show t/K=x from ht.1,
    show t%K=i.val from ht.2]
  change (R + replicate k ((n+3-(x/C)*(x%C)-R.sum)/k), x/C, x%C, i.val) = _
  rw [hdu.1, hdu.2, hrec, ← hR]


/-- Number of partitions of the indicated size. -/
def partitionCount (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- Number of size-n partitions whose boundary profile is closed under addition. -/
noncomputable def semigroupCount (n : ℕ) : ℕ := by
  classical exact Fintype.card {p : Nat.Partition n // Closed p}

private theorem packing_bound {n K : ℕ} (hn : threshold K ≤ n) :
    K * semigroupCount n ≤ 4 * partitionCount n := by
  classical
  let f (a : {p : Nat.Partition n // Closed p} × Fin K) :=
    Classical.choose (pack_exists hn (encode a.1) a.2)
  have dec (a : {p : Nat.Partition n // Closed p} × Fin K) :
      readKey n K (cutoff K) (blockSize K) (f a) =
        ((encode a.1).tail,(encode a.1).d,(encode a.1).u,a.2.val) :=
    Classical.choose_spec (pack_exists hn (encode a.1) a.2)
  have hf : Function.Injective f := by
    intro a b h
    have g := (dec a).symm.trans ((congrArg (readKey n K (cutoff K) (blockSize K)) h).trans (dec b))
    simp only [Prod.mk.injEq] at g
    exact Prod.ext (encode_inj n (code_ext g.1 g.2.1 g.2.2.1)) (Fin.ext g.2.2.2)
  have bound := Fintype.card_le_of_injective f hf
  simpa [Tag, semigroupCount, partitionCount, Nat.mul_comm] using bound

/-- Cumulative counts include the empty partition. -/
def cumulative (a : ℕ → ℕ) (N : ℕ) : ℕ := ∑ i ∈ Finset.range (N+1), a i

private theorem cumulative_succ (a : ℕ → ℕ) (N : ℕ) :
    cumulative a (N+1) = cumulative a N + a (N+1) := Finset.sum_range_succ ..

private theorem partitionCount_pos (n : ℕ) : 0 < partitionCount n := by
  unfold partitionCount
  exact Fintype.card_pos

private theorem cumulative_pos_bound (n : ℕ) :
    n+1 ≤ cumulative partitionCount n := by
  induction n with
  | zero => simp [cumulative]; have := partitionCount_pos 0; omega
  | succ n ih => rw [cumulative_succ]; have := partitionCount_pos (n+1); omega

private theorem cumulative_packing (K : ℕ) :
    ∃ T, ∀ N ≥ T, K * cumulative semigroupCount N ≤ 5 * cumulative partitionCount N := by
  let t := threshold K
  let c := K * cumulative semigroupCount t
  have step (i : ℕ) : K * cumulative semigroupCount (t+i) ≤
      c + 4 * cumulative partitionCount (t+i) := by
    induction i with
    | zero => dsimp [c]; simp
    | succ i ih =>
      have h := packing_bound (K := K) (n := t+i+1) (by dsimp [t]; omega)
      rw [Nat.add_succ, cumulative_succ, cumulative_succ, Nat.mul_add, Nat.mul_add]
      omega
  refine ⟨max t c, ?_⟩
  intro N hN
  have ht : t ≤ N := le_trans (le_max_left ..) hN
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ht
  have := step i
  have hp := cumulative_pos_bound (t+i)
  have hc : c ≤ t+i := le_trans (le_max_right ..) hN
  omega

private theorem ratio_zero {a b : ℕ → ℕ} (M : ℕ) (hp : ∀ n, 0 < b n)
    (bound : ∀ K : ℕ, ∃ T, ∀ n ≥ T, K*a n ≤ M*b n) :
    Tendsto (fun n => (a n : ℝ) / (b n : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt ((M : ℝ)/ε)
  have hKM := (div_lt_iff₀ hε).mp hK
  obtain ⟨T,hT⟩ := bound K
  refine ⟨T, ?_⟩
  intro n hn
  have hb : (0 : ℝ) < b n := by exact_mod_cast hp n
  have h : (K : ℝ) * a n ≤ (M : ℝ) * b n := by exact_mod_cast hT n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hb).2
  have hkpos : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
  exact (mul_lt_mul_iff_right₀ hkpos).mp (by
    calc
      (K : ℝ) * a n ≤ (M : ℝ) * b n := h
      _ < ((K : ℝ) * ε) * b n := mul_lt_mul_of_pos_right hKM hb
      _ = (K : ℝ) * (ε * b n) := mul_assoc ..)

/-- At a single size the proportion of numerical semigroup partitions tends to zero. -/
theorem fixed_size_density_zero :
    Tendsto (fun n => (semigroupCount n : ℝ) / (partitionCount n : ℝ)) atTop (𝓝 0) :=
  ratio_zero 4 partitionCount_pos (fun K => ⟨threshold K, fun _ hn => packing_bound hn⟩)

/-- Constantin–Houston-Edwards–Kaplan, Conjecture 8.1 (arXiv:1509.06077v1).
Among partitions of size at most N, the numerical-semigroup proportion tends to zero. -/
theorem conjecture_8_1 :
    Tendsto (fun N => (cumulative semigroupCount N : ℝ) / (cumulative partitionCount N : ℝ))
      atTop (𝓝 0) :=
  ratio_zero 5 (fun n => by have := cumulative_pos_bound n; omega) cumulative_packing

/-- Every boundary profile is a numerical set. -/
theorem profile_is_numerical_set {n : ℕ} (p : Nat.Partition n) :
    0 ∈ profile p ∧ (profile p)ᶜ.Finite := by
  constructor
  · refine ⟨0, ?_⟩
    unfold label
    simp only [zero_add]
    exact Multiset.countP_eq_zero.mpr (fun a ha => not_le.mpr (p.parts_pos ha))
  · apply (Finset.range (n+p.parts.card)).finite_toSet.subset
    intro x hx
    apply Finset.mem_range.mpr
    by_contra h
    have hle : n + p.parts.card ≤ x := Nat.le_of_not_lt h
    have hc : p.parts.countP (· ≤ x-p.parts.card) = p.parts.card :=
      Multiset.countP_eq_card.mpr fun a ha => by
        have := Nat.Partition.le_of_mem_parts ha
        omega
    apply hx
    exact ⟨x-p.parts.card, by unfold label; omega⟩

/-- In the source's gap description each missing step contributes one row.
Its width is the number of horizontal steps strictly before that gap. -/
def gapRows (G : Finset ℕ) : Multiset ℕ := G.val.map (Nat.count (· ∉ G))

/-- Recovering horizontal steps from gap-defined rows recovers the original
numerical set, independently of its closure properties. -/
theorem profile_of_gap_rows {n : ℕ} {p : Nat.Partition n} (G : Finset ℕ)
    (rows : p.parts = gapRows G) : profile p = (↑G : Set ℕ)ᶜ := by
  let P := fun x : ℕ => x ∉ G
  have hInf : (Set.ofPred P).Infinite := G.finite_toSet.infinite_compl
  have labels (j : ℕ) : label p j = Nat.nth P j := by
    let x := Nat.nth P j
    have hx : P x := Nat.nth_mem_of_infinite hInf j
    have hj : Nat.count P x = j := Nat.count_nth_of_infinite hInf j
    have hfilter : G.filter (fun g => Nat.count P g ≤ j) =
        (Finset.range x).filter (· ∈ G) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_range]
      have hle : Nat.count P g ≤ j ↔ g ≤ x := Nat.count_le_iff_le_nth hInf
      rw [hle]
      change x ∉ G at hx
      constructor
      · rintro ⟨hg, h⟩
        exact ⟨lt_of_le_of_ne h (fun h' => hx (h' ▸ hg)), hg⟩
      · rintro ⟨h,hg⟩
        exact ⟨hg,h.le⟩
    have split := (Finset.range x).card_filter_add_card_filter_not P
    simp only [Finset.card_range] at split
    rw [Nat.count_eq_card_filter_range] at hj
    have gaps : (Finset.range x).filter (fun g => ¬P g) = (Finset.range x).filter (· ∈ G) := by
      ext g
      simp [P]
    rw [gaps, hj] at split
    unfold label
    rw [rows, gapRows, Multiset.countP_map]
    change j + (G.filter (fun g => Nat.count P g ≤ j)).card = x
    rwa [hfilter]
  unfold profile
  rw [funext labels]
  exact Nat.range_nth_of_infinite hInf

open Classical in
/-- Young diagrams of size at most N. -/
noncomputable def diagrams (N : ℕ) : Finset YoungDiagram :=
  Finset.univ.biUnion (fun k : Fin (N+1) =>
    Finset.univ.image (fun p : Nat.Partition k.val => YoungDiagram.ofPartition p))

/-- The numerical set with finite gap set G contains zero, is closed under addition,
and gives the diagram's row multiset by the source's profile construction. -/
def associated (D : YoungDiagram) : Prop :=
  ∃ G : Finset ℕ, 0 ∉ G ∧
    (∀ a ∉ G, ∀ b ∉ G, a+b ∉ G) ∧ (D.rowLens : Multiset ℕ) = gapRows G

private theorem diagram_mem {N : ℕ} {D : YoungDiagram} :
    D ∈ diagrams N ↔ D.card ≤ N := by
  classical
  unfold diagrams
  constructor
  · intro h
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hk
    have := k.isLt
    simp; omega
  · intro h
    refine Finset.mem_biUnion.mpr ⟨⟨D.card, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨D.toPartition rfl, Finset.mem_univ _, by simp⟩

private theorem partition_heq {m n : ℕ} {a : Nat.Partition m} {b : Nat.Partition n}
    (h : m = n) (hparts : a.parts = b.parts) : HEq a b := by
  subst n
  exact heq_of_eq (Nat.Partition.ext hparts)

private noncomputable def diagramEquiv (N : ℕ) :
    ↥(diagrams N) ≃ Σ k : Fin (N+1), Nat.Partition k.val where
  toFun D := ⟨⟨D.val.card, by have := diagram_mem.mp D.property; omega⟩, D.val.toPartition rfl⟩
  invFun z := ⟨YoungDiagram.ofPartition z.2, diagram_mem.mpr (by simp; have := z.1.isLt; omega)⟩
  left_inv D := Subtype.ext (by simp)
  right_inv z := by
    obtain ⟨⟨k,hk⟩,p⟩ := z
    apply Sigma.ext
    · apply Fin.ext
      simp
    · dsimp
      exact partition_heq (by simp) (by simp [YoungDiagram.toPartition])

private theorem associated_closed {n : ℕ} {p : Nat.Partition n}
    (h : associated (YoungDiagram.ofPartition p)) : Closed p := by
  obtain ⟨G,_,add,rows⟩ := h
  have r : p.parts = gapRows G := by simpa using rows
  unfold Closed
  rw [profile_of_gap_rows G r]
  exact add

open Classical in
/-- Conjecture 8.1 using Young diagrams and the original definition via the
width of the row associated to each gap. -/
theorem conjecture_8_1_gap_rows :
    Tendsto (fun N => (((diagrams N).filter associated).card : ℝ) / ((diagrams N).card : ℝ))
      atTop (𝓝 0) := by
  classical
  have den (N : ℕ) : (diagrams N).card = cumulative partitionCount N := by
    have eq := Fintype.card_congr (diagramEquiv N)
    unfold cumulative
    rw [← Fin.sum_univ_eq_sum_range partitionCount (N+1)]
    simpa [partitionCount] using eq
  have num (N : ℕ) : ((diagrams N).filter associated).card ≤ cumulative semigroupCount N := by
    let f (D : ↥((diagrams N).filter associated)) :
        Σ k : Fin (N+1), {p : Nat.Partition k.val // Closed p} := by
      let z := diagramEquiv N ⟨D.val,(Finset.mem_filter.mp D.property).1⟩
      refine ⟨z.1,z.2,associated_closed ?_⟩
      simpa [z,diagramEquiv] using (Finset.mem_filter.mp D.property).2
    have hf : Function.Injective f := by
      intro a b h
      have g := congrArg (fun z : Σ k : Fin (N+1), {p : Nat.Partition k.val // Closed p} =>
        YoungDiagram.ofPartition z.2.val) h
      exact Subtype.ext (by simpa [f,diagramEquiv] using g)
    have h := Fintype.card_le_of_injective f hf
    unfold cumulative
    rw [← Fin.sum_univ_eq_sum_range semigroupCount (N+1)]
    simpa [semigroupCount] using h
  apply squeeze_zero (fun _ => by positivity) _ conjecture_8_1
  intro N
  rw [den]
  exact div_le_div_of_nonneg_right (by exact_mod_cast num N) (by positivity)

#print axioms doubling_bijection
#print axioms doubling_convolution
#print axioms fixed_size_density_zero
#print axioms conjecture_8_1
#print axioms conjecture_8_1_gap_rows

end SemigroupDensity
