/-
  lib/LinPi.lean — T46 shared library (G1700, G1701): first-order π-adic expansions in ℤ[ζ_ℓ]
  (ℓ = n + 2 prime, n ≥ 1, π = 1 − ζ):  Lin α c d :⇔ α = c + π·d + π²R with c, d ∈ ℤ.

    lin_cast      transport along c = c′, d = d′
    lin_zero, lin_add, lin_mul, lin_sum
    lin_tpow      ζ^e = 1 + π·(−e) + π²W
    lin_digit     Lin 0 c d ⇒ ℓ ∣ c ∧ ℓ ∣ d
    lin_prim      Lin α c d, ℓ ∣ d ⇒ α ≡ c (mod π²)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PrimaryMore
import lib.PiCong

namespace LibLinPi
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibPrimaryMul

variable (n : Nat)

/-- α = c + π·d + π²R -/
def Lin (α : TP Int n) (c d : Int) : Prop :=
  ∃ R : TP Int n, α = (phiR n).add ((phiR n).add (mono LibInt.intR n 0 c)
    ((phiR n).mul (LibNormOneMinus.oneSubT n) (mono LibInt.intR n 0 d)))
    ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R)

theorem lin_cast (α : TP Int n) (c d c' d' : Int) (h : Lin n α c d) (hc : c = c') (hd : d = d') : Lin n α c' d' := by
  rw [← hc, ← hd]; exact h

theorem lin_zero : Lin n (phiR n).zero LibInt.intR.zero LibInt.intR.zero :=
  ⟨(phiR n).zero, by
    rw [show mono LibInt.intR n 0 LibInt.intR.zero = (phiR n).zero from (LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)).1]
    lib_ring⟩

theorem lin_add (α β : TP Int n) (c d c' d' : Int) (h : Lin n α c d) (h' : Lin n β c' d') :
    Lin n ((phiR n).add α β) (LibInt.intR.add c c') (LibInt.intR.add d d') := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨S, hS⟩ := h'
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  refine ⟨(phiR n).add R S, ?_⟩
  rw [hR, hS, show mono LibInt.intR n 0 (LibInt.intR.add c c') = (phiR n).add (mono LibInt.intR n 0 c) (mono LibInt.intR n 0 c')
    from hm.2.2.1 c c', show mono LibInt.intR n 0 (LibInt.intR.add d d') = (phiR n).add (mono LibInt.intR n 0 d) (mono LibInt.intR n 0 d')
    from hm.2.2.1 d d']
  generalize mono LibInt.intR n 0 c = C; generalize mono LibInt.intR n 0 d = D
  generalize mono LibInt.intR n 0 c' = C'; generalize mono LibInt.intR n 0 d' = D'; lib_ring

theorem lin_mul (α β : TP Int n) (c d c' d' : Int) (h : Lin n α c d) (h' : Lin n β c' d') :
    Lin n ((phiR n).mul α β) (LibInt.intR.mul c c') (LibInt.intR.add (LibInt.intR.mul c d') (LibInt.intR.mul c' d)) := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨S, hS⟩ := h'
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  have mA : ∀ a b : Int, mono LibInt.intR n 0 (LibInt.intR.add a b) = (phiR n).add (mono LibInt.intR n 0 a) (mono LibInt.intR n 0 b) :=
    fun a b => hm.2.2.1 a b
  have mM : ∀ a b : Int, mono LibInt.intR n 0 (LibInt.intR.mul a b) = (phiR n).mul (mono LibInt.intR n 0 a) (mono LibInt.intR n 0 b) :=
    fun a b => hm.2.2.2 a b
  generalize hP : LibNormOneMinus.oneSubT n = P at hR hS
  refine ⟨(phiR n).add ((phiR n).add ((phiR n).add ((phiR n).mul (mono LibInt.intR n 0 d) (mono LibInt.intR n 0 d'))
      ((phiR n).mul ((phiR n).add (mono LibInt.intR n 0 c) ((phiR n).mul P (mono LibInt.intR n 0 d))) S))
      ((phiR n).mul R ((phiR n).add (mono LibInt.intR n 0 c') ((phiR n).mul P (mono LibInt.intR n 0 d')))))
      ((phiR n).mul ((phiR n).mul ((phiR n).mul P P) R) S), ?_⟩
  rw [hR, hS, hP, mM, mA, mM, mM]
  generalize LibNormOneMinus.oneSubT n = Q at hP
  subst hP
  generalize mono LibInt.intR n 0 c = C; generalize mono LibInt.intR n 0 d = D
  generalize mono LibInt.intR n 0 c' = C'; generalize mono LibInt.intR n 0 d' = D'; lib_ring

theorem lin_sum {A : Type} (f : A → TP Int n) (c d : A → Int) (h : ∀ x, Lin n (f x) (c x) (d x)) :
    ∀ l : List A, Lin n (sum (toSemi (phiR n)) f l) (sum (toSemi LibInt.intR) c l) (sum (toSemi LibInt.intR) d l)
  | [] => lin_zero n
  | x :: l => lin_add n _ _ _ _ _ _ (h x) (lin_sum f c d h l)

/-- **ζ^e = 1 + π·(−e) + π²W.** -/
theorem lin_tpow (e : Nat) : Lin n (pw (phiR n) (tt LibInt.intR n) e) LibInt.intR.one (LibInt.intR.neg (Int.ofNat e)) := by
  obtain ⟨W, hW⟩ := LibTPowPi.tpow_pi n e
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  refine ⟨W, ?_⟩
  rw [hW, LibValOneMinus.castN_phi, show mono LibInt.intR n 0 (LibInt.intR.neg (Int.ofNat e)) = (phiR n).neg (mono LibInt.intR n 0 (Int.ofNat e))
    from LibFrobCyc.hom_neg LibInt.intR (phiR n) _ hm _, show mono LibInt.intR n 0 LibInt.intR.one = (phiR n).one from hm.2.1]
  generalize mono LibInt.intR n 0 (Int.ofNat e) = E; generalize LibNormOneMinus.oneSubT n = P; lib_ring

variable (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2))

include hn hl in
/-- **Lin 0 c d ⇒ ℓ ∣ c, ℓ ∣ d.** -/
theorem lin_digit (c d : Int) (h : Lin n (phiR n).zero c d) :
    (∃ q : Int, c = LibInt.intR.mul q (Int.ofNat (n + 2))) ∧ (∃ q : Int, d = LibInt.intR.mul q (Int.ofNat (n + 2))) := by
  obtain ⟨R, hR⟩ := h
  refine LibPrimaryUnique.digit1 n hn hl c d ((phiR n).neg R) ?_
  have e : (phiR n).add (mono LibInt.intR n 0 c) ((phiR n).mul (LibNormOneMinus.oneSubT n) (mono LibInt.intR n 0 d))
      = (phiR n).add ((phiR n).add ((phiR n).add (mono LibInt.intR n 0 c) ((phiR n).mul (LibNormOneMinus.oneSubT n) (mono LibInt.intR n 0 d)))
        ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R))
        ((phiR n).neg ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R)) := by
    generalize (phiR n).add (mono LibInt.intR n 0 c) ((phiR n).mul (LibNormOneMinus.oneSubT n) (mono LibInt.intR n 0 d)) = X; lib_ring
  rw [e, ← hR]; lib_ring

include hn hl in
/-- **Lin α c d, ℓ ∣ d ⇒ α ≡ c (mod π²).** -/
theorem lin_prim (α : TP Int n) (c d : Int) (h : Lin n α c d) (hd : ∃ q : Int, d = LibInt.intR.mul q (Int.ofNat (n + 2))) :
    Prim n α c := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨S, hS⟩ := LibPiCong.pi_sq_int n hn hl (mono LibInt.intR n 0 d) (phiR n).zero d hd (by
    generalize mono LibInt.intR n 0 d = D; lib_ring)
  refine ⟨(phiR n).add ((phiR n).mul (LibNormOneMinus.oneSubT n) S) R, ?_⟩
  rw [hR, hS]; generalize LibNormOneMinus.oneSubT n = P; lib_ring

end LibLinPi

#print axioms LibLinPi.lin_cast
#print axioms LibLinPi.lin_zero
#print axioms LibLinPi.lin_add
#print axioms LibLinPi.lin_mul
#print axioms LibLinPi.lin_sum
#print axioms LibLinPi.lin_tpow
#print axioms LibLinPi.lin_digit
#print axioms LibLinPi.lin_prim
