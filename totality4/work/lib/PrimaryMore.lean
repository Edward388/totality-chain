/-
  lib/PrimaryMore.lean — T46 shared library (G1695, G1697, G1698, G1699): more on primary elements modulo π²
  (ℓ = n + 2 prime, n ≥ 1, π = 1 − ζ, Prim α c :⇔ α ≡ c (mod π²)).

    prim_class      Prim α c ∧ Prim α c′ ⇒ ℓ ∣ c − c′
    prim_const      Prim c c
    neg_primary, add_primary
    pF_primary      Π_{j<N} f(j) ≡ c^N when each f(j) ≡ c
    norm_primary    Prim α c ⇒ ℓ ∣ N(α) − c^(ℓ−1)
    conj_split      J·σ_{−1}J = p, Prim J c ⇒ ℓ ∣ p − c²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PrimaryMul
import lib.PrimaryUnique
import lib.ConjProd

namespace LibPrimaryMore
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibPrimaryMul LibVandEval

variable (n : Nat)

theorem prim_const (c : Int) : Prim n (mono LibInt.intR n 0 c) c :=
  ⟨(phiR n).zero, by generalize mono LibInt.intR n 0 c = C; lib_ring⟩

theorem neg_primary (α : TP Int n) (c : Int) (h : Prim n α c) : Prim n ((phiR n).neg α) (LibInt.intR.neg c) := by
  obtain ⟨R, hR⟩ := h
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  refine ⟨(phiR n).neg R, ?_⟩
  rw [hR, show mono LibInt.intR n 0 (LibInt.intR.neg c) = (phiR n).neg (mono LibInt.intR n 0 c)
    from LibFrobCyc.hom_neg LibInt.intR (phiR n) _ hm c]
  generalize mono LibInt.intR n 0 c = C; lib_ring

theorem add_primary (α β : TP Int n) (c d : Int) (hα : Prim n α c) (hβ : Prim n β d) :
    Prim n ((phiR n).add α β) (LibInt.intR.add c d) := by
  obtain ⟨R, hR⟩ := hα
  obtain ⟨S, hS⟩ := hβ
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  refine ⟨(phiR n).add R S, ?_⟩
  rw [hR, hS, show mono LibInt.intR n 0 (LibInt.intR.add c d) = (phiR n).add (mono LibInt.intR n 0 c) (mono LibInt.intR n 0 d)
    from hm.2.2.1 c d]
  generalize mono LibInt.intR n 0 c = C; generalize mono LibInt.intR n 0 d = D; lib_ring

variable (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2))

include hn hl in
/-- **α ≡ c and α ≡ c′ (mod π²) ⇒ ℓ ∣ c − c′.** -/
theorem prim_class (α : TP Int n) (c c' : Int) (h : Prim n α c) (h' : Prim n α c') :
    ∃ q : Int, LibInt.intR.add c (LibInt.intR.neg c') = LibInt.intR.mul q (Int.ofNat (n + 2)) := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨R', hR'⟩ := h'
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  refine (LibPrimaryUnique.digit1 n hn hl _ 0 ((phiR n).add R' ((phiR n).neg R)) ?_).1
  rw [show mono LibInt.intR n 0 (LibInt.intR.add c (LibInt.intR.neg c'))
      = (phiR n).add (mono LibInt.intR n 0 c) ((phiR n).neg (mono LibInt.intR n 0 c')) from
    (hm.2.2.1 c _).trans (congrArg ((phiR n).add (mono LibInt.intR n 0 c)) (LibFrobCyc.hom_neg LibInt.intR (phiR n) _ hm c')),
    show mono LibInt.intR n 0 0 = (phiR n).zero from hm.1]
  have e : mono LibInt.intR n 0 c = (phiR n).add (mono LibInt.intR n 0 c') ((phiR n).add
      ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R')
      ((phiR n).neg ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R))) := by
    have k := hR.symm.trans hR'
    rw [show mono LibInt.intR n 0 c = (phiR n).add ((phiR n).add (mono LibInt.intR n 0 c)
        ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R))
        ((phiR n).neg ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R)) by
      generalize mono LibInt.intR n 0 c = C; lib_ring, k]
    generalize mono LibInt.intR n 0 c' = C'; lib_ring
  rw [e]; generalize mono LibInt.intR n 0 c' = C'; generalize LibNormOneMinus.oneSubT n = P; lib_ring

/-- **A product of N elements ≡ c is ≡ c^N.** -/
theorem pF_primary (c : Int) : ∀ (N : Nat) (f : Nat → TP Int n), (∀ j, j < N → Prim n (f j) c) →
    Prim n (pF (phiR n) f N) (pw LibInt.intR c N)
  | 0, _, _ => ⟨(phiR n).zero, by
      show (phiR n).one = (phiR n).add (mono LibInt.intR n 0 1) _
      rw [show mono LibInt.intR n 0 1 = (phiR n).one from rfl]; lib_ring⟩
  | N + 1, f, h => by
    have e := mul_primary n _ _ _ _ (h 0 (Nat.succ_pos N)) (pF_primary c N (fun i => f (i + 1)) (fun j hj => h (j + 1) (Nat.succ_lt_succ hj)))
    rw [show LibInt.intR.mul c (pw LibInt.intR c N) = pw LibInt.intR c (N + 1) by
      show _ = LibInt.intR.mul (pw LibInt.intR c N) c; generalize pw LibInt.intR c N = x; lib_ring] at e
    exact e

include hn hl in
/-- **α ≡ c (mod π²) ⇒ ℓ ∣ N(α) − c^(ℓ−1).** -/
theorem norm_primary (α : TP Int n) (c : Int) (h : Prim n α c) :
    ∃ q : Int, LibInt.intR.add (LibNormPhi.nP n α) (LibInt.intR.neg (pw LibInt.intR c (n + 1))) = LibInt.intR.mul q (Int.ofNat (n + 2)) := by
  have hp := pF_primary n c (n + 1) (fun j => sig n (j + 1) α) (fun j hj => by
    obtain ⟨b, q, hab⟩ := LibConjProd.inv_ell n hl (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)
    exact sig_primary n hn (j + 1) b q hab α c h)
  have e : Prim n (LibConjProd.cprod n α) (pw LibInt.intR c (n + 1)) := hp
  rw [LibConjProd.conj_prod n hn hl] at e
  exact prim_class n hn hl _ _ _ (prim_const n _) e

include hn hl in
/-- **J·σ_{−1}J = p and J ≡ c (mod π²) ⇒ ℓ ∣ p − c².** -/
theorem conj_split (J : TP Int n) (p c : Int) (hJ : (phiR n).mul J (sig n (n + 1) J) = mono LibInt.intR n 0 p)
    (h : Prim n J c) :
    ∃ q : Int, LibInt.intR.add p (LibInt.intR.neg (LibInt.intR.mul c c)) = LibInt.intR.mul q (Int.ofNat (n + 2)) := by
  have e := conj_primary n hn J c h
  rw [hJ] at e
  exact prim_class n hn hl _ _ _ (prim_const n p) e

end LibPrimaryMore

#print axioms LibPrimaryMore.prim_const
#print axioms LibPrimaryMore.neg_primary
#print axioms LibPrimaryMore.add_primary
#print axioms LibPrimaryMore.prim_class
#print axioms LibPrimaryMore.pF_primary
#print axioms LibPrimaryMore.norm_primary
#print axioms LibPrimaryMore.conj_split
