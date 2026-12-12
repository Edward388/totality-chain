/-
  stmt/clay/HaarScale — T45C-c5: the S^3 moments under a linear substitution x ↦ O x whose rows are orthogonal with
  common squared length c (left or right multiplication by a rational quaternion q, c = |q|^2):
    conv_sm         conv (x^m ∘ O) ≡ substM O (exponents of m)              (term-list equivalence Eqv)
    mono_scale      momP (x^m ∘ O) = c^{|m|/2} · momP (x^m)
    momP_subst      momP (F ∘ O) = Σ_t d_t c^{|m_t|/2} momP (x^{m_t})       (F = Σ_t d_t x^{m_t}, variables < 4)
  From stmt/clay/GaussRotS.rot_invS through the Gaussian bridge of stmt/clay/HaarGM.  Lean 4 core only, no axioms.
-/
import stmt.clay.HaarPos
import stmt.clay.GaussRotS

namespace Open.YangMillsC.HaarScale

open LibRat Open.YangMills Open.YangMillsC LibRing SU2Char Gauss GaussPoly GaussSubst GaussRot GaussQuat GaussSphere
open Open.YangMillsC.HaarGM Open.YangMillsC.GaussRotS

/-- the linear form of row k of O, as a polynomial in the variables 0..3 -/
def Lsub (O : Nat → Nat → Q) (k : Nat) : MP := [(O k 0, [0]), (O k 1, [1]), (O k 2, [2]), (O k 3, [3])]

theorem conv_L (O : Nat → Nat → Q) (k : Nat) : conv (Lsub O k) = lin 4 O k := rfl

theorem z0 : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (z0 n)

theorem o1 : ∀ n : Nat, 1 + n = n + 1
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (o1 n)

/-- the variables of a monomial are below 4 -/
def V4 (m : List Nat) : Prop := ∀ v, v ∈ m → v < 4

theorem ex_cons (v : Nat) (hv : v < 4) (m : List Nat) : ex (v :: m) = incAt v (ex m) := by
  rcases lt4 v hv with h | h | h | h <;> subst h
  · show [1 + cntN 0 m, 0 + cntN 1 m, 0 + cntN 2 m, 0 + cntN 3 m] = [cntN 0 m + 1, cntN 1 m, cntN 2 m, cntN 3 m]
    rw [z0, z0, z0, o1]
  · show [0 + cntN 0 m, 1 + cntN 1 m, 0 + cntN 2 m, 0 + cntN 3 m] = [cntN 0 m, cntN 1 m + 1, cntN 2 m, cntN 3 m]
    rw [z0, z0, z0, o1]
  · show [0 + cntN 0 m, 0 + cntN 1 m, 1 + cntN 2 m, 0 + cntN 3 m] = [cntN 0 m, cntN 1 m, cntN 2 m + 1, cntN 3 m]
    rw [z0, z0, z0, o1]
  · show [0 + cntN 0 m, 0 + cntN 1 m, 0 + cntN 2 m, 1 + cntN 3 m] = [cntN 0 m, cntN 1 m, cntN 2 m, cntN 3 m + 1]
    rw [z0, z0, z0, o1]

theorem sumL_ex : ∀ m : List Nat, V4 m → sumL (ex m) = m.length
  | [], _ => rfl
  | v :: m, h => by
    have ih := sumL_ex m (fun w hw => h w (List.Mem.tail _ hw))
    have ih' : cntN 0 m + (cntN 1 m + (cntN 2 m + (cntN 3 m + 0))) = m.length := ih
    show _ = m.length + 1
    rw [ex_cons v (h v (List.Mem.head _)) m]
    rcases lt4 v (h v (List.Mem.head _)) with e | e | e | e <;> subst e
    · show (cntN 0 m + 1) + (cntN 1 m + (cntN 2 m + (cntN 3 m + 0))) = m.length + 1
      rw [← ih']; generalize cntN 0 m = a; generalize cntN 1 m = b; generalize cntN 2 m = c; generalize cntN 3 m = d; lib_nat
    · show cntN 0 m + ((cntN 1 m + 1) + (cntN 2 m + (cntN 3 m + 0))) = m.length + 1
      rw [← ih']; generalize cntN 0 m = a; generalize cntN 1 m = b; generalize cntN 2 m = c; generalize cntN 3 m = d; lib_nat
    · show cntN 0 m + (cntN 1 m + ((cntN 2 m + 1) + (cntN 3 m + 0))) = m.length + 1
      rw [← ih']; generalize cntN 0 m = a; generalize cntN 1 m = b; generalize cntN 2 m = c; generalize cntN 3 m = d; lib_nat
    · show cntN 0 m + (cntN 1 m + (cntN 2 m + ((cntN 3 m + 1) + 0))) = m.length + 1
      rw [← ih']; generalize cntN 0 m = a; generalize cntN 1 m = b; generalize cntN 2 m = c; generalize cntN 3 m = d; lib_nat

theorem zeros_eqv (O : Nat → Nat → Q) : ∀ (j k : Nat), Eqv ratR 4 (substM ratR 4 O k (zerosL j)) (one ratR 4)
  | 0, _ => eqv_refl ratR 4 _
  | j + 1, k => by
    show Eqv ratR 4 (mulP ratR (one ratR 4) (substM ratR 4 O (k + 1) (zerosL j))) (one ratR 4)
    refine eqv_trans ratR 4 _ _ _ (eqv_mul_l ratR 4 _ _ _ (lenP_one ratR 4) (zeros_eqv O j (k + 1))) ?_
    rw [mulP_one ratR 4 _ (lenP_one ratR 4)]
    exact eqv_scale_one ratR 4 _

/-- **the substituted monomial as a term list** -/
theorem conv_sm (O : Nat → Nat → Q) : ∀ m : List Nat, V4 m →
    Eqv ratR 4 (conv (substMono (Lsub O) m)) (substM ratR 4 O 0 (ex m))
  | [], _ => by
    show Eqv ratR 4 (one ratR 4) (substM ratR 4 O 0 (zerosL 4))
    exact eqv_symm ratR 4 _ _ (zeros_eqv O 4 0)
  | v :: m, h => by
    have hv : v < 4 := h v (List.Mem.head _)
    have ih := conv_sm O m (fun w hw => h w (List.Mem.tail _ hw))
    show Eqv ratR 4 (conv (mpMul (Lsub O v) (substMono (Lsub O) m))) (substM ratR 4 O 0 (ex (v :: m)))
    rw [conv_mul, conv_L, ex_cons v hv]
    have si := subst_inc ratR 4 O (ex m) 0 v hv
    rw [Nat.zero_add] at si
    exact eqv_trans ratR 4 _ _ _ (eqv_mul_l ratR 4 _ _ _ (lenP_linF 4 O v 4) ih) (eqv_symm ratR 4 _ _ si)

theorem hom_L (O : Nat → Nat → Q) (k : Nat) : HomP 4 1 (lin 4 O k) := by
  show HomP 4 1 [(O k 0, [1, 0, 0, 0]), (O k 1, [0, 1, 0, 0]), (O k 2, [0, 0, 1, 0]), (O k 3, [0, 0, 0, 1])]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem hom_sm (O : Nat → Nat → Q) : ∀ m : List Nat, HomP 4 m.length (conv (substMono (Lsub O) m))
  | [] => by show HomP 4 0 [(oneQ, [0, 0, 0, 0])]; exact ⟨rfl, rfl, trivial⟩
  | v :: m => by
    show HomP 4 (m.length + 1) (conv (mpMul (Lsub O v) (substMono (Lsub O) m)))
    rw [conv_mul, conv_L, ← o1]
    exact hom_mulP ratR 4 1 m.length _ (hom_sm O m) _ (hom_L O v)

theorem WL_hom (s : Nat) : ∀ U : List (Term Q), HomP 4 s U → WL U = mulQ (Gp ratR U) (wq s)
  | [], _ => by show ratR.zero = ratR.mul ratR.zero (wq s); lib_ring
  | t :: U, h => by
    show ratR.add (ratR.mul t.1 (ratR.mul (qN (GM t.2)) (wq (sumL t.2)))) (WL U) =
      ratR.mul (ratR.add (ratR.mul t.1 (cN ratR (GM t.2))) (Gp ratR U)) (wq s)
    have h' : t.2.length = 4 ∧ sumL t.2 = s ∧ HomP 4 s U := h
    rw [h'.2.1, WL_hom s U h'.2.2, HaarPos.cN_q]
    show ratR.add (ratR.mul t.1 (ratR.mul (qN (GM t.2)) (wq s))) (ratR.mul (Gp ratR U) (wq s)) = _
    lib_ring

theorem mom1 (m : List Nat) (hm : V4 m) : momP [(oneQ, m)] = mulQ (qN (GM (ex m))) (wq m.length) := by
  rw [momP_WL]
  show ratR.add (ratR.mul ratR.one (ratR.mul (qN (GM (ex m))) (wq (sumL (ex m))))) ratR.zero = _
  rw [sumL_ex m hm]
  show _ = ratR.mul (qN (GM (ex m))) (wq m.length)
  lib_ring

/-- **one monomial under a scaled orthogonal substitution** -/
theorem mono_scale (O : Nat → Nat → Q) (c : Q) (hO : OrthS ratR 4 O c) (m : List Nat) (hm : V4 m) :
    momP (substMono (Lsub O) m) = mulQ (wpow ratR c m.length) (momP [(oneQ, m)]) := by
  rw [momP_WL, WL_hom _ _ (hom_sm O m), Gp_eq_Bf ratR 4 _ (len_conv _), conv_sm O m hm (one ratR 4) (lenP_one ratR 4),
    ← Gp_eq_Bf ratR 4 _ (lenP_substM ratR 4 O 0 _), rot_invS ratR 4 O c hO (ex m) rfl, sumL_ex m hm, mom1 m hm,
    HaarPos.cN_q]
  show ratR.mul (ratR.mul (wpow ratR c m.length) (qN (GM (ex m)))) (wq m.length) =
    ratR.mul (wpow ratR c m.length) (ratR.mul (qN (GM (ex m))) (wq m.length))
  generalize wpow ratR c m.length = w; generalize qN (GM (ex m)) = g; generalize wq m.length = q
  lib_ring

/-- the scaled moment sum -/
def sumW (c : Q) : MP → Q
  | [] => zeroQ
  | (d, m) :: r => addQ (mulQ d (mulQ (wpow ratR c m.length) (momP [(oneQ, m)]))) (sumW c r)

/-- **a polynomial in the four coordinates under a scaled orthogonal substitution** -/
theorem momP_subst (O : Nat → Nat → Q) (c : Q) (hO : OrthS ratR 4 O c) :
    ∀ F : MP, (∀ t, t ∈ F → V4 t.2) → momP (subst (Lsub O) F) = sumW c F
  | [], _ => rfl
  | (d, m) :: r, h => by
    show momP (mpScale d [] (substMono (Lsub O) m) ++ subst (Lsub O) r) = _
    rw [HaarLin.momP_app, HaarLin.momP_scale, mono_scale O c hO m (h (d, m) (List.Mem.head _)),
      momP_subst O c hO r (fun t ht => h t (List.Mem.tail _ ht))]
    rfl

end Open.YangMillsC.HaarScale

#print axioms Open.YangMillsC.HaarScale.conv_L
#print axioms Open.YangMillsC.HaarScale.z0
#print axioms Open.YangMillsC.HaarScale.o1
#print axioms Open.YangMillsC.HaarScale.ex_cons
#print axioms Open.YangMillsC.HaarScale.sumL_ex
#print axioms Open.YangMillsC.HaarScale.zeros_eqv
#print axioms Open.YangMillsC.HaarScale.conv_sm
#print axioms Open.YangMillsC.HaarScale.hom_L
#print axioms Open.YangMillsC.HaarScale.hom_sm
#print axioms Open.YangMillsC.HaarScale.WL_hom
#print axioms Open.YangMillsC.HaarScale.mom1
#print axioms Open.YangMillsC.HaarScale.mono_scale
#print axioms Open.YangMillsC.HaarScale.momP_subst
