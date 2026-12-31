/-
  lib/E3Minors.lean — T46 shared library, cycle 652 (G450a): e3 = sum of principal 3×3 minors (any n).

    m3 B r s u   principal minor on rows/columns r, s, u (d3)
    e3_minors    e3(B) = Σ_{r<s<u} m3 B r s u          (equals the recursive e3 of E3Rec, all n)
  Lean 4 core only, no axioms.
-/
import lib.E5More

namespace LibE3Minors
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCharQuad LibE3Rec LibPermRows LibE2Minors LibD3Rows LibQ3Form

variable {R : Type} (K : CRing R)

def m3 (B : Nat → Nat → R) (r s u : Nat) : R := d3 K (fun c => B r c) (fun c => B s c) (fun c => B u c) r s u

def S3m (n : Nat) (B : Nat → Nat → R) : R :=
  sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u) (m3 K B r s u))) (rng n)) (rng n)) (rng n)

def G (B : Nat → Nat → R) (s u : Nat) : R :=
  K.mul (B 0 (s + 1)) (K.add (K.mul (B (s + 1) 0) (B (u + 1) (u + 1))) (K.neg (K.mul (B (s + 1) (u + 1)) (B (u + 1) 0))))

theorem m3_split (B : Nat → Nat → R) (s u : Nat) :
    m3 K B 0 (s + 1) (u + 1) = K.add (K.add (K.mul (B 0 0) (m2 K (sh B) s u)) (K.neg (G K B s u))) (K.neg (G K B u s)) := by
  unfold m3 d3 m2 G sh; dsimp only; lib_ring

theorem G_diag (B : Nat → Nat → R) (s : Nat) : G K B s s = K.zero := by
  unfold G; generalize B 0 (s + 1) = a; generalize B (s + 1) 0 = b; generalize B (s + 1) (s + 1) = c; lib_ring

theorem GG (n : Nat) (B : Nat → Nat → R) : sum (toSemi K) (fun s => sum (toSemi K) (fun u => G K B s u) (rng n)) (rng n)
    = sum (toSemi K) (fun t => K.mul (B 0 (t + 1)) (K.add (K.mul (B (t + 1) 0) (trace (toSemi K) n (sh B)))
        (K.neg (sum (toSemi K) (fun r => K.mul (B (t + 1) (r + 1)) (B (r + 1) 0)) (rng n))))) (rng n) := by
  apply sum_ext (toSemi K); intro s
  unfold G
  refine Eq.trans (mul_sum (toSemi K) _ _ _).symm (congrArg (K.mul (B 0 (s + 1))) ?_)
  refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
  rw [LibSum.sum_neg K]
  exact congr (congrArg K.add (mul_sum (toSemi K) _ _ _).symm) rfl

/-- Symmetrization in two indices: Σ_{s<u} (G(s,u) + G(u,s)) = Σ_{s,u} G(s,u). -/
theorem symm2 (n : Nat) (B : Nat → Nat → R) :
    sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K s u) (K.add (G K B s u) (G K B u s))) (rng n)) (rng n)
      = sum (toSemi K) (fun s => sum (toSemi K) (fun u => G K B s u) (rng n)) (rng n) := by
  refine Eq.trans (sum_ext (toSemi K) _ (fun s => sum (toSemi K) (fun u => K.add (K.mul (I K s u) (G K B s u)) (K.mul (I K s u) (G K B u s))) (rng n)) (fun s =>
    sum_ext (toSemi K) _ _ (fun u => by generalize I K s u = d; generalize G K B s u = a; generalize G K B u s = b; lib_ring) _) _) ?_
  refine Eq.trans (sum_ext (toSemi K) _ _ (fun s => LibSum.sum_add (toSemi K) _ _ _) _) ?_
  refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
  rw [sum_swap (toSemi K) (fun s u => K.mul (I K s u) (G K B u s))]
  refine Eq.trans (LibSum.sum_add (toSemi K) _ _ _).symm ?_
  apply sum_ext (toSemi K); intro s
  refine Eq.trans (LibSum.sum_add (toSemi K) _ _ _).symm ?_
  apply sum_ext (toSemi K); intro u
  show K.add (K.mul (I K s u) (G K B s u)) (K.mul (I K u s) (G K B s u)) = G K B s u
  cases Nat.lt_or_ge s u with
  | inl h => rw [LibE5Rec.I_lt K s u h, LibE5Rec.I_ge K u s (Nat.le_of_lt h)]; generalize G K B s u = g; lib_ring
  | inr h =>
    cases Nat.lt_or_ge u s with
    | inl h' => rw [LibE5Rec.I_ge K s u h, LibE5Rec.I_lt K u s h']; generalize G K B s u = g; lib_ring
    | inr h' =>
      have e : s = u := Nat.le_antisymm h' h
      subst e; rw [G_diag]; generalize I K s s = d; lib_ring

theorem e3_minors : ∀ (n : Nat) (B : Nat → Nat → R), e3 K n B = S3m K n B
  | 0, _ => rfl
  | n + 1, B => by
    show K.add (K.add (e3 K n (sh B)) (K.mul (B 0 0) (e2 K n (sh B))))
        (K.neg (sum (toSemi K) (fun t => K.mul (B 0 (t + 1))
          (K.add (K.mul (B (t + 1) 0) (trace (toSemi K) n (sh B)))
            (K.neg (sum (toSemi K) (fun r => K.mul (B (t + 1) (r + 1)) (B (r + 1) 0)) (rng n))))) (rng n))) = S3m K (n + 1) B
    rw [e3_minors n (sh B), e2_minors K n (sh B), ← GG, ← symm2]
    unfold S3m S2m
    rw [LibDetKernel.sum_split0 K n]
    have hr0 : sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K 0 s) (K.mul (I K s u) (m3 K B 0 s u))) (rng (n + 1))) (rng (n + 1))
        = K.add (K.mul (B 0 0) (sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (indK (toSemi K) (decide (s < u))) (m2 K (sh B) s u)) (rng n)) (rng n)))
            (K.neg (sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K s u) (K.add (G K B s u) (G K B u s))) (rng n)) (rng n))) := by
      rw [split_drop K n _ (by
        refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun u => by
          show K.mul (I K 0 0) _ = K.zero; rw [I_zero]; exact DetChain.zero_mul' K _) _) (sum_zero (toSemi K) _))]
      refine Eq.trans (sum_ext (toSemi K) _ (fun s => sum (toSemi K) (fun u => K.add (K.mul (indK (toSemi K) (decide (s < u))) (K.mul (B 0 0) (m2 K (sh B) s u)))
          (K.neg (K.mul (I K s u) (K.add (G K B s u) (G K B u s))))) (rng n)) (fun s => by
        rw [split_drop K n _ (by show K.mul (I K 0 (s + 1)) (K.mul (I K (s + 1) 0) _) = K.zero; rw [I_zero]; generalize I K 0 (s + 1) = a; generalize m3 K B 0 (s + 1) 0 = d; show K.mul a (K.mul K.zero d) = K.zero; lib_ring)]
        apply sum_ext (toSemi K); intro u
        rw [I_0s, I_succ, m3_split]
        unfold I
        generalize indK (toSemi K) (decide (s < u)) = d; generalize m2 K (sh B) s u = x; generalize G K B s u = g1; generalize G K B u s = g2
        generalize B 0 0 = a; lib_ring) _) ?_
      rw [dsub]
      refine congr (congrArg K.add ?_) rfl
      refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
      apply sum_ext (toSemi K); intro s
      refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
      apply sum_ext (toSemi K); intro u
      show _ = K.mul _ (K.mul _ _)
      generalize indK (toSemi K) (decide (s < u)) = d; generalize m2 K (sh B) s u = x; generalize B 0 0 = a; lib_ring
    have hr1 : sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K (r + 1) s) (K.mul (I K s u) (m3 K B (r + 1) s u))) (rng (n + 1))) (rng (n + 1))) (rng n)
        = sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u) (m3 K (sh B) r s u))) (rng n)) (rng n)) (rng n) := by
      apply sum_ext (toSemi K); intro r
      rw [split_drop K n _ (by
        refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun u => by
          show K.mul (I K (r + 1) 0) _ = K.zero; rw [I_zero]; exact DetChain.zero_mul' K _) _) (sum_zero (toSemi K) _))]
      apply sum_ext (toSemi K); intro s
      rw [split_drop K n _ (by show K.mul (I K (r + 1) (s + 1)) (K.mul (I K (s + 1) 0) _) = K.zero; rw [I_zero]; generalize I K (r + 1) (s + 1) = a; generalize m3 K B (r + 1) (s + 1) 0 = d; show K.mul a (K.mul K.zero d) = K.zero; lib_ring)]
      apply sum_ext (toSemi K); intro u
      rw [I_succ, I_succ]; rfl
    rw [hr0, hr1]
    generalize sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u) (m3 K (sh B) r s u))) (rng n)) (rng n)) (rng n) = X
    generalize sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (indK (toSemi K) (decide (s < u))) (m2 K (sh B) s u)) (rng n)) (rng n) = Y
    generalize sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K s u) (K.add (G K B s u) (G K B u s))) (rng n)) (rng n) = Z
    generalize B 0 0 = a
    show _ = K.add (K.add (K.mul a Y) (K.neg Z)) X
    lib_ring

end LibE3Minors

#print axioms LibE3Minors.e3_minors

#print axioms LibE3Minors.m3_split
#print axioms LibE3Minors.G_diag
#print axioms LibE3Minors.GG
#print axioms LibE3Minors.symm2
