/-
  ym/Recode — T45, CL1-b3, step 4b, route 3, step 3-4c: numberings of the links and the invariance of the product Haar integral.
    Cod         a numbering of the valid elements of a type by 0, …, n − 1 (encoding, decoding and the two inverse laws)
    int_recode  **if F at c equals F' at c' whenever c and c' carry the same link variables under two numberings, then ∫ F = ∫ F'**
    cnat, crev  the numbers below n in the natural and in the reversed order
    csum, cprod, cmap   numberings of sums and products, and transport along a bijection
  With these pieces the order of the links of ym/Unroll, the box numberings and the exchange of the four directions are numberings of one
  set of links, and no permutation has to be written down.  Lean 4 core only, no axioms.
-/
import ym.SliceFlux

namespace Recode

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut PermLink SliceKer
open BoxMap (dm dm_eq dm_spec)

structure Cod (K : Type) (V : K → Prop) (n : Nat) where
  enc : K → Nat
  dec : Nat → K
  lt : ∀ k, V k → enc k < n
  val : ∀ d, d < n → V (dec d)
  de : ∀ k, V k → dec (enc k) = k
  ed : ∀ d, d < n → enc (dec d) = d

/-! ## configurations from functions -/

def tb (f : Nat → Nat → Q) : Nat → Nat → Cf
  | _, 0 => []
  | i, n + 1 => f i :: tb f (i + 1) n

theorem tb_len (f : Nat → Nat → Q) : ∀ n i, (tb f i n).length = n
  | 0, _ => rfl
  | n + 1, i => congrArg Nat.succ (tb_len f n (i + 1))

theorem tb_gt (f : Nat → Nat → Q) : ∀ n i d, d < n → gt (tb f i n) d = f (i + d)
  | 0, _, d, h => absurd h (Nat.not_lt_zero d)
  | _ + 1, _, 0, _ => rfl
  | n + 1, i, d + 1, h => by
    show gt (tb f (i + 1) n) d = f (i + (d + 1))
    rw [tb_gt f n (i + 1) d (Nat.lt_of_succ_lt_succ h), show i + 1 + d = i + (d + 1) by lib_nat]

theorem tb_uc (f : Nat → Nat → Q) : ∀ n i, (∀ d, d < n → ∃ ρ, n4 ρ = ratR.one ∧ f (i + d) = qv ρ) → UC (tb f i n)
  | 0, _, _ => SlabInt.uc_nil
  | n + 1, i, h => fun σ hσ => by
    cases hσ with
    | head => exact h 0 (Nat.succ_pos n)
    | tail _ k => exact tb_uc f n (i + 1) (fun d hd => by
        rw [show i + 1 + d = i + (d + 1) by lib_nat]
        exact h (d + 1) (Nat.succ_lt_succ hd)) σ k

theorem gt_un : ∀ (c : Cf) (d : Nat), d < c.length → UC c → ∃ ρ, n4 ρ = ratR.one ∧ gt c d = qv ρ
  | [], d, h, _ => absurd h (Nat.not_lt_zero d)
  | σ :: _, 0, _, u => u σ (List.Mem.head _)
  | _ :: c, d + 1, h, u => gt_un c d (Nat.lt_of_succ_lt_succ h) (fun x hx => u x (List.Mem.tail _ hx))

/-! ## two numberings -/

section
variable {K : Type} {V : K → Prop} {n : Nat} (A B : Cod K V n)

/-- from the numbers of A to the numbers of B -/
def tr2 (d : Nat) : Nat := cond (Nat.blt d n) (B.enc (A.dec d)) d

theorem tr2_lt (d : Nat) (h : d < n) : tr2 A B d = B.enc (A.dec d) := by
  unfold tr2
  rw [HaarSwap.blt_t h]
  rfl

theorem tr2_ge (d : Nat) (h : n ≤ d) : tr2 A B d = d := by
  unfold tr2
  rw [HaarSwap.blt_f h]
  rfl

theorem tr2_in (d : Nat) (h : d < n) : tr2 A B d < n := by
  rw [tr2_lt A B d h]
  exact B.lt _ (A.val d h)

theorem tr2_inv (d : Nat) (h : d < n) : tr2 A B (tr2 B A d) = d := by
  rw [tr2_lt A B _ (tr2_in B A d h), tr2_lt B A d h, A.de _ (B.val d h), B.ed d h]

theorem tr2_perm : Perm n (tr2 A B) (tr2 B A) :=
  ⟨tr2_in B A, tr2_inv A B, fun d h => by
    cases Nat.lt_or_ge d n with
    | inl g => exact tr2_inv B A d g
    | inr g =>
      rw [tr2_ge A B d g] at h
      exact absurd (Nat.lt_of_lt_of_le h g) (Nat.lt_irrefl d)⟩

/-- **the integral does not depend on the numbering of the links** -/
theorem int_recode (F F' : MP)
    (h : ∀ c c' : Cf, c.length = n → c'.length = n → UC c → UC c' → (∀ k, V k → gt c' (A.enc k) = gt c (B.enc k)) → evC SU2.N F c = evC SU2.N F' c') :
    integN SU2 haarSU2 n F = integN SU2 haarSU2 n F' := by
  rw [← integN_ren SU2 haarSU2 n (Nat.succ_pos 7) (tr2 A B) (tr2 B A) (TransLink.renV 8 (tr2 A B)) (tr2_perm A B) (TransLink.isRen 8 (tr2 A B)) F']
  refine int_eq n _ _ (fun c hc uc => ?_)
  have hl := tb_len (fun d => gt c (tr2 A B d)) n 0
  have hg : ∀ d, gt c (tr2 A B d) = gt (tb (fun d => gt c (tr2 A B d)) 0 n) d := fun d => by
    cases Nat.lt_or_ge d n with
    | inl g =>
      rw [tb_gt _ n 0 d g, Nat.zero_add]
    | inr g =>
      obtain ⟨f, ef⟩ := LibNatSub.le_ex g
      have o1 := gt_out c f
      have o2 := gt_out (tb (fun d => gt c (tr2 A B d)) 0 n) f
      rw [hc, ← ef] at o1
      rw [hl, ← ef] at o2
      rw [tr2_ge A B d g, o1, o2]
  refine (h c _ hc hl uc (tb_uc _ n 0 (fun d hd => ?_)) (fun k hk => ?_)).trans (ev_ren (tr2 A B) F' c _ hg).symm
  · rw [Nat.zero_add]
    exact gt_un c _ (by rw [hc]; exact tr2_in A B d hd) uc
  · rw [← hg, tr2_lt A B _ (A.lt k hk), A.de k hk]

end

/-! ## building numberings -/

def cnat (n : Nat) : Cod Nat (fun k => k < n) n := ⟨fun k => k, fun d => d, fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩

theorem rev_lt (n k : Nat) (h : k < n) : n - 1 - k < n ∧ n - 1 - (n - 1 - k) = k := by
  obtain ⟨e, he⟩ := LibNatSub.le_ex (show k + 1 ≤ n from h)
  have e1 : n - 1 - k = e := by
    rw [he, show k + 1 + e = k + e + 1 by lib_nat, LibNatSub.add_sub_r, LibNatSub.add_sub_l]
  rw [e1]
  constructor
  · rw [he, show k + 1 + e = e + (k + 1) by lib_nat]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos k)
  · rw [he, show k + 1 + e = e + k + 1 by lib_nat, LibNatSub.add_sub_r, LibNatSub.add_sub_l]

/-- the numbers below n in reversed order -/
def crev (n : Nat) : Cod Nat (fun k => k < n) n :=
  ⟨fun k => n - 1 - k, fun d => n - 1 - d, fun k h => (rev_lt n k h).1, fun d h => (rev_lt n d h).1, fun k h => (rev_lt n k h).2, fun d h => (rev_lt n d h).2⟩

section
variable {K L : Type} {V : K → Prop} {W : L → Prop} {m n : Nat}

def Vs (V : K → Prop) (W : L → Prop) : Sum K L → Prop
  | .inl k => V k
  | .inr l => W l

/-- first the elements of A, then those of B -/
def csum (A : Cod K V m) (B : Cod L W n) : Cod (Sum K L) (Vs V W) (m + n) where
  enc := fun s => match s with
    | .inl k => A.enc k
    | .inr l => m + B.enc l
  dec := fun d => cond (Nat.blt d m) (.inl (A.dec d)) (.inr (B.dec (d - m)))
  lt := fun s h => by
    cases s with
    | inl k => exact Nat.lt_of_lt_of_le (A.lt k h) (Nat.le_add_right m n)
    | inr l => exact Nat.add_lt_add_left (B.lt l h) m
  val := fun d h => by
    cases Nat.lt_or_ge d m with
    | inl g =>
      rw [HaarSwap.blt_t g]
      exact A.val d g
    | inr g =>
      obtain ⟨e, ee⟩ := LibNatSub.le_ex g
      rw [HaarSwap.blt_f g, ee, LibNatSub.add_sub_l]
      rw [ee] at h
      refine B.val e ?_
      cases Nat.lt_or_ge e n with
      | inl q => exact q
      | inr q => exact absurd (Nat.lt_of_lt_of_le h (Nat.add_le_add_left q m)) (Nat.lt_irrefl _)
  de := fun s h => by
    cases s with
    | inl k =>
      show cond (Nat.blt (A.enc k) m) (Sum.inl (A.dec (A.enc k))) _ = Sum.inl k
      rw [HaarSwap.blt_t (A.lt k h), A.de k h]
      rfl
    | inr l =>
      show cond (Nat.blt (m + B.enc l) m) _ (Sum.inr (B.dec (m + B.enc l - m))) = Sum.inr l
      rw [HaarSwap.blt_f (Nat.le_add_right m _), LibNatSub.add_sub_l, B.de l h]
      rfl
  ed := fun d h => by
    cases Nat.lt_or_ge d m with
    | inl g =>
      rw [HaarSwap.blt_t g]
      exact A.ed d g
    | inr g =>
      obtain ⟨e, ee⟩ := LibNatSub.le_ex g
      rw [HaarSwap.blt_f g, ee, LibNatSub.add_sub_l]
      rw [ee] at h
      refine congrArg (Nat.add m) (B.ed e ?_)
      cases Nat.lt_or_ge e n with
      | inl q => exact q
      | inr q => exact absurd (Nat.lt_of_lt_of_le h (Nat.add_le_add_left q m)) (Nat.lt_irrefl _)

theorem dm_in (d : Nat) (h : d < m * n) : (dm n d).1 < m ∧ (dm n d).2 < n ∧ (dm n d).1 * n + (dm n d).2 = d := by
  have hn : 0 < n := by
    cases n with
    | zero => exact absurd h (Nat.not_lt_zero d)
    | succ n => exact Nat.succ_pos n
  obtain ⟨h1, h2⟩ := dm_spec n hn d
  refine ⟨?_, h1, h2.symm⟩
  cases Nat.lt_or_ge (dm n d).1 m with
  | inl g => exact g
  | inr g =>
    have a : m * n ≤ d := Nat.le_trans (Nat.mul_le_mul g (Nat.le_refl n)) (Nat.le_trans (Nat.le_add_right _ (dm n d).2) (Nat.le_of_eq h2.symm))
    exact absurd (Nat.lt_of_lt_of_le h a) (Nat.lt_irrefl d)

/-- pairs, the second component running first -/
def cprod (A : Cod K V m) (B : Cod L W n) : Cod (K × L) (fun p => V p.1 ∧ W p.2) (m * n) where
  enc := fun p => A.enc p.1 * n + B.enc p.2
  dec := fun d => (A.dec (dm n d).1, B.dec (dm n d).2)
  lt := fun p h => TwistBox.mix _ _ _ _ (A.lt _ h.1) (B.lt _ h.2)
  val := fun d h => ⟨A.val _ (dm_in d h).1, B.val _ (dm_in d h).2.1⟩
  de := fun p h => by
    rw [dm_eq n _ _ (B.lt _ h.2), A.de _ h.1, B.de _ h.2]
  ed := fun d h => by
    obtain ⟨h1, h2, h3⟩ := dm_in d h
    show A.enc (A.dec (dm n d).1) * n + B.enc (B.dec (dm n d).2) = d
    rw [A.ed _ h1, B.ed _ h2]
    exact h3

/-- transport along a bijection of the valid elements -/
def cmap (A : Cod K V n) (f : K → L) (g : L → K) (hf : ∀ k, V k → W (f k)) (hg : ∀ l, W l → V (g l)) (gf : ∀ k, V k → g (f k) = k) (fg : ∀ l, W l → f (g l) = l) : Cod L W n where
  enc := fun l => A.enc (g l)
  dec := fun d => f (A.dec d)
  lt := fun l h => A.lt _ (hg l h)
  val := fun d h => hf _ (A.val d h)
  de := fun l h => by rw [A.de _ (hg l h), fg l h]
  ed := fun d h => by rw [gf _ (A.val d h), A.ed d h]

end

end Recode

#print axioms Recode.int_recode
#print axioms Recode.crev
#print axioms Recode.csum
#print axioms Recode.cprod
#print axioms Recode.cmap
