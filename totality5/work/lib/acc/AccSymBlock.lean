/-
  lib/acc/AccSymBlock.lean — T46 shared library, P vs NP cell 5' (round 276, W37 tool (e)). Designed to avoid W33 and
  W8: the general form of the symmetric depth-2 MOD_6 certificates of work/certs/w37e/symd2.py, proved for every n.
  Model: a weight vector of w ones and u zeros; the bottom family (k, b, c) is c copies of the count
  vS b k w u = Σ_{j ≤ k, b ∤ j} C(w, j)·C(u, k − j) (the number of true gates [Σ_S x ≢ 0 mod b] over size-k subsets
  S); TT fam w u is the MOD_6 top sum. If every k is < P = p^a then shifting P ones into zeros does not change TT
  modulo p (tt_shift). sym_block: if (w, u) is congruent in this sense to a point where TT ≡ 0 (mod 6) once with
  P = 2^a and once with P = 3^b, then TT ≡ 0 (mod 6) at (w, u) — so a target-1 weight is forced to output 0.
    ind, term, sumT, vS, TT, Bnd, Rel, sub_le', cgp_mulL, term_shift, sumT_shift, vS_shift, tt_shift, rel_tt,
    prime1_one, prime1_two, cg_of_md6_2, cg_of_md6_3, sym_block
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccChPer
import lib.acc.AccW37Break
import lib.PrimePow

namespace LibAccSymBlock
open LibMod LibAccBinom LibAccLucas3 LibAccLucas LibAccLucasP LibAccDigitsP LibAccChPer LibAccW37Break

def ind (b j : Nat) : Nat := match md b j with
  | 0 => 0
  | _ + 1 => 1

def term (b k w u j : Nat) : Nat := ind b j * (ch w j * ch u (k - j))

def sumT (b k w u : Nat) : Nat → Nat
  | 0 => term b k w u 0
  | i + 1 => sumT b k w u i + term b k w u (i + 1)

def vS (b k w u : Nat) : Nat := sumT b k w u k

/-- top sum of a family list (k, b, c). -/
def TT : List (Nat × Nat × Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | (k, b, c) :: fs, w, u => c * vS b k w u + TT fs w u

/-- all bottom fan-ins below P. -/
def Bnd (P : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (k, _, _) :: fs => k < P ∧ Bnd P fs

theorem sub_le' (k : Nat) : ∀ j : Nat, k - j ≤ k
  | 0 => Nat.le_refl k
  | j + 1 => Nat.le_trans (Nat.pred_le (k - j)) (sub_le' k j)

theorem cgp_mulL {p x y : Nat} (c : Nat) (h : CgP p x y) : CgP p (c * x) (c * y) := by
  rw [Nat.mul_comm c x, Nat.mul_comm c y]; exact cgp_mul c h

theorem term_shift (k : Nat) (hp : LibZp.Prime1 k) (a b K A B t j : Nat) (hK : K < (k + 1) ^ a) (hj : j ≤ K) :
    CgP (k + 1) (term b K (A + (k + 1) ^ a * t) B j) (term b K A (B + (k + 1) ^ a * t) j) := by
  have h1 := chp_shift k hp a A t j (Nat.lt_of_le_of_lt hj hK)
  have h2 := cgp_symm (chp_shift k hp a B t (K - j) (Nat.lt_of_le_of_lt (sub_le' K j) hK))
  exact cgp_mulL _ (cgp_trans (cgp_mul _ h1) (cgp_mulL _ h2))

theorem sumT_shift (k : Nat) (hp : LibZp.Prime1 k) (a b K A B t : Nat) (hK : K < (k + 1) ^ a) :
    ∀ i, i ≤ K → CgP (k + 1) (sumT b K (A + (k + 1) ^ a * t) B i) (sumT b K A (B + (k + 1) ^ a * t) i)
  | 0, h => term_shift k hp a b K A B t 0 hK h
  | i + 1, h => cgp_add (sumT_shift k hp a b K A B t hK i (Nat.le_trans (Nat.le_succ i) h))
      (term_shift k hp a b K A B t (i + 1) hK h)

theorem vS_shift (k : Nat) (hp : LibZp.Prime1 k) (a b K A B t : Nat) (hK : K < (k + 1) ^ a) :
    CgP (k + 1) (vS b K (A + (k + 1) ^ a * t) B) (vS b K A (B + (k + 1) ^ a * t)) :=
  sumT_shift k hp a b K A B t hK K (Nat.le_refl K)

/-- **Lucas block: the MOD_6 top sum is unchanged modulo p by moving p^a ones to zeros.** -/
theorem tt_shift (k : Nat) (hp : LibZp.Prime1 k) (a A B t : Nat) :
    ∀ fs, Bnd ((k + 1) ^ a) fs → CgP (k + 1) (TT fs (A + (k + 1) ^ a * t) B) (TT fs A (B + (k + 1) ^ a * t))
  | [], _ => cgp_refl _ _
  | (K, b, c) :: fs, ⟨hK, hf⟩ => cgp_add (cgp_mulL c (vS_shift k hp a b K A B t hK)) (tt_shift k hp a A B t fs hf)

/-- (w, u) and (w', u') differ by moving P·t ones to zeros, either way. -/
def Rel (P w u w' u' : Nat) : Prop :=
  ∃ A B t, (w = A + P * t ∧ u = B ∧ w' = A ∧ u' = B + P * t) ∨ (w' = A + P * t ∧ u' = B ∧ w = A ∧ u = B + P * t)

theorem rel_tt (k : Nat) (hp : LibZp.Prime1 k) (a : Nat) (fs : List (Nat × Nat × Nat)) (hb : Bnd ((k + 1) ^ a) fs)
    (w u w' u' : Nat) (h : Rel ((k + 1) ^ a) w u w' u') : CgP (k + 1) (TT fs w u) (TT fs w' u') :=
  match h with
  | ⟨A, B, t, Or.inl ⟨e1, e2, e3, e4⟩⟩ => by rw [e1, e2, e3, e4]; exact tt_shift k hp a A B t fs hb
  | ⟨A, B, t, Or.inr ⟨e1, e2, e3, e4⟩⟩ => by rw [e1, e2, e3, e4]; exact cgp_symm (tt_shift k hp a A B t fs hb)

theorem prime1_one : LibZp.Prime1 1 := fun d hd =>
  match d, hd with
  | 0, ⟨c, h⟩ => absurd (h.trans (Nat.zero_mul c)) (by decide)
  | 1, _ => Or.inl rfl
  | 2, _ => Or.inr rfl
  | d + 3, h => absurd (LibPrimePow.le_of_dvd (by decide : 0 < 2) h) (fun h' =>
      Nat.not_succ_le_self 2 (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left 2 d)) h'))

theorem prime1_two : LibZp.Prime1 2 := fun d hd =>
  match d, hd with
  | 0, ⟨c, h⟩ => absurd (h.trans (Nat.zero_mul c)) (by decide)
  | 1, _ => Or.inl rfl
  | 2, h => absurd (md_zero_of_dvd (by decide : 0 < 2) h) (by decide)
  | 3, _ => Or.inr rfl
  | d + 4, h => absurd (LibPrimePow.le_of_dvd (by decide : 0 < 3) h) (fun h' =>
      Nat.not_succ_le_self 3 (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left 3 d)) h'))

theorem cg_of_md6_2 (x : Nat) (h : md 6 x = 0) : CgP 2 x 0 := by
  have s := spec 6 x
  rw [h] at s
  refine ⟨0, 3 * dv 6 x, ?_⟩
  generalize dv 6 x = q at s ⊢
  rw [s]; lib_nat

theorem cg_of_md6_3 (x : Nat) (h : md 6 x = 0) : CgP 3 x 0 := by
  have s := spec 6 x
  rw [h] at s
  refine ⟨0, 2 * dv 6 x, ?_⟩
  generalize dv 6 x = q at s ⊢
  rw [s]; lib_nat

/-- **Symmetric depth-2 MOD_6 impossibility (general form of the symd2 certificates).** -/
theorem sym_block (fs : List (Nat × Nat × Nat)) (a b : Nat) (h2 : Bnd (2 ^ a) fs) (h3 : Bnd (3 ^ b) fs)
    (w u w0 u0 w1 u1 : Nat) (r0 : Rel (2 ^ a) w u w0 u0) (r1 : Rel (3 ^ b) w u w1 u1)
    (z0 : md 6 (TT fs w0 u0) = 0) (z1 : md 6 (TT fs w1 u1) = 0) : md 6 (TT fs w u) = 0 := by
  have c2 : md 2 (TT fs w u) = 0 :=
    cgp_md 1 _ 0 (by decide) (cgp_trans (rel_tt 1 prime1_one a fs h2 w u w0 u0 r0) (cg_of_md6_2 _ z0))
  have c3 : md 3 (TT fs w u) = 0 :=
    cgp_md 2 _ 0 (by decide) (cgp_trans (rel_tt 2 prime1_two b fs h3 w u w1 u1 r1) (cg_of_md6_3 _ z1))
  have e := crt6 (TT fs w u) 0 0 (c2.trans (by decide)) (c3.trans (by decide))
  exact e.trans (by decide)

end LibAccSymBlock

#print axioms LibAccSymBlock.sub_le'
#print axioms LibAccSymBlock.cgp_mulL
#print axioms LibAccSymBlock.term_shift
#print axioms LibAccSymBlock.sumT_shift
#print axioms LibAccSymBlock.vS_shift
#print axioms LibAccSymBlock.tt_shift
#print axioms LibAccSymBlock.rel_tt
#print axioms LibAccSymBlock.prime1_one
#print axioms LibAccSymBlock.prime1_two
#print axioms LibAccSymBlock.cg_of_md6_2
#print axioms LibAccSymBlock.cg_of_md6_3
#print axioms LibAccSymBlock.sym_block
