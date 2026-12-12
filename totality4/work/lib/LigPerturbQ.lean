/-
  lib/LigPerturbQ.lean — T46 shared library (G1440, G1416): the Liggett defect under triangular weights.

  a(t)_i = (1 + t e_i) a_i, e_i = C(i+1,2) (QuadWeightConv.tri), T = a⋆a, V = b⋆b (b_j = (j+1)a_(j+1)), E = (e·a)⋆(e·a), n = k+2.
    self_quad   T(t)_(k+2) = (1 + t e_(k+2)) T_(k+2) − t V_k + t² E_(k+2)
    defect_q    D(t) := (n+1)T(t)_(n+1)² − (n+2)T(t)_nT(t)_(n+2) = D0 + t·L1 + t²·c2 + t³·c3 + t⁴·c4  with α_j = e_jT_j − V_(j−2):
                  L1 = 2(n+1)T_(n+1)α_(n+1) − (n+2)(T_nα_(n+2) + α_nT_(n+2)),
                  c2 = (n+1)(α_(n+1)² + 2T_(n+1)E_(n+1)) − (n+2)(T_nE_(n+2) + α_nα_(n+2) + E_nT_(n+2)),
                  c3 = 2(n+1)α_(n+1)E_(n+1) − (n+2)(α_nE_(n+2) + E_nα_(n+2)),   c4 = (n+1)E_(n+1)² − (n+2)E_nE_(n+2)
    l1_eq       L1 = 2 e_(n+1)·D0 − (n+2)T_nT_(n+2) + P2,  P2 = (n+2)(T_nV_n + T_(n+2)V_(n−2)) − 2(n+1)T_(n+1)V_(n−1)
  (the pure weight derivative of OPEN_LEMMAS G1416; e_(n+1) = C(n+2,2)).  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadWeightConv

namespace LibLigPerturbQ
open DetChain LibRing LibNewton LibLinWeightConv LibQuadWeightConv

variable {R : Type} (K : CRing R)

def qa (t : R) (a : Nat → R) : Nat → R := fun i => K.mul (lw K t (castN K (tri i))) (a i)
def db (a : Nat → R) : Nat → R := fun j => K.mul (castN K (j + 1)) (a (j + 1))
def ea (a : Nat → R) : Nat → R := fun i => K.mul (castN K (tri i)) (a i)
/-- α_(k+2) = e_(k+2) T_(k+2) − V_k. -/
def al (a : Nat → R) (k : Nat) : R := K.add (K.mul (castN K (tri (k + 2))) (cv K a a (k + 2))) (K.neg (cv K (db K a) (db K a) k))

theorem self_quad (t : R) (a : Nat → R) (k : Nat) :
    cv K (qa K t a) (qa K t a) (k + 2)
      = K.add (K.add (cv K a a (k + 2)) (K.mul t (al K a k))) (K.mul (K.mul t t) (cv K (ea K a) (ea K a) (k + 2))) := by
  have h := quad_conv K t a (k + 2) 0 a
  have hb : ∀ i, K.mul (castN K (i + 0)) (a i) = sh K (db K a) i := by
    intro i; cases i with
    | zero => show K.mul K.zero (a 0) = K.zero; lib_ring
    | succ i => rfl
  have hb' : ∀ j, K.mul (castN K j) (a j) = sh K (db K a) j := hb
  have h2 : cv K (fun i => K.mul (castN K (i + 0)) (a i)) (fun j => K.mul (castN K j) (a j)) (k + 2)
      = cv K (sh K (db K a)) (sh K (db K a)) (k + 1 + 1) :=
    cv_ext K (k + 2) _ _ _ _ (fun i => hb i) (fun j => hb' j)
  rw [h2, cv_sh_l K _ _ (k + 1), cv_sh_r K k] at h
  have e : cv K (qa K t a) (qa K t a) (k + 2)
      = cv K (fun i => K.mul (lw K t (castN K (tri (i + 0)))) (a i)) (fun j => K.mul (lw K t (castN K (tri j))) (a j)) (k + 2) := rfl
  rw [e, h]
  show K.add (K.mul (lw K t (castN K (tri (k + 2)))) (cv K a a (k + 2)))
      (K.add (K.neg (K.mul t (cv K (db K a) (db K a) k))) (K.mul (K.mul t t) (cv K (ea K a) (ea K a) (k + 2)))) = _
  unfold lw al; lib_ring

theorem defect_q (t : R) (a : Nat → R) (k : Nat) :
    K.add (K.mul (castN K (k + 3)) (K.mul (cv K (qa K t a) (qa K t a) (k + 3)) (cv K (qa K t a) (qa K t a) (k + 3))))
      (K.neg (K.mul (castN K (k + 4)) (K.mul (cv K (qa K t a) (qa K t a) (k + 2)) (cv K (qa K t a) (qa K t a) (k + 4)))))
    = K.add (K.add (K.mul (castN K (k + 3)) (K.mul (cv K a a (k + 3)) (cv K a a (k + 3))))
          (K.neg (K.mul (castN K (k + 4)) (K.mul (cv K a a (k + 2)) (cv K a a (k + 4))))))
      (K.add (K.mul t (K.add (K.mul (K.add (castN K (k + 3)) (castN K (k + 3))) (K.mul (cv K a a (k + 3)) (al K a (k + 1))))
            (K.neg (K.mul (castN K (k + 4)) (K.add (K.mul (cv K a a (k + 2)) (al K a (k + 2))) (K.mul (al K a k) (cv K a a (k + 4))))))))
        (K.add (K.mul (K.mul t t) (K.add (K.mul (castN K (k + 3)) (K.add (K.mul (al K a (k + 1)) (al K a (k + 1)))
              (K.mul (K.add K.one K.one) (K.mul (cv K a a (k + 3)) (cv K (ea K a) (ea K a) (k + 3))))))
            (K.neg (K.mul (castN K (k + 4)) (K.add (K.add (K.mul (cv K a a (k + 2)) (cv K (ea K a) (ea K a) (k + 4)))
                (K.mul (al K a k) (al K a (k + 2)))) (K.mul (cv K (ea K a) (ea K a) (k + 2)) (cv K a a (k + 4))))))))
          (K.add (K.mul (K.mul t (K.mul t t)) (K.add (K.mul (K.add (castN K (k + 3)) (castN K (k + 3)))
                (K.mul (al K a (k + 1)) (cv K (ea K a) (ea K a) (k + 3))))
              (K.neg (K.mul (castN K (k + 4)) (K.add (K.mul (al K a k) (cv K (ea K a) (ea K a) (k + 4)))
                (K.mul (cv K (ea K a) (ea K a) (k + 2)) (al K a (k + 2))))))))
            (K.mul (K.mul (K.mul t t) (K.mul t t)) (K.add (K.mul (castN K (k + 3)) (K.mul (cv K (ea K a) (ea K a) (k + 3)) (cv K (ea K a) (ea K a) (k + 3))))
              (K.neg (K.mul (castN K (k + 4)) (K.mul (cv K (ea K a) (ea K a) (k + 2)) (cv K (ea K a) (ea K a) (k + 4)))))))))) := by
  have h2 := self_quad K t a k
  have h3 : cv K (qa K t a) (qa K t a) (k + 3)
      = K.add (K.add (cv K a a (k + 3)) (K.mul t (al K a (k + 1)))) (K.mul (K.mul t t) (cv K (ea K a) (ea K a) (k + 3))) :=
    self_quad K t a (k + 1)
  have h4 : cv K (qa K t a) (qa K t a) (k + 4)
      = K.add (K.add (cv K a a (k + 4)) (K.mul t (al K a (k + 2)))) (K.mul (K.mul t t) (cv K (ea K a) (ea K a) (k + 4))) :=
    self_quad K t a (k + 2)
  rw [h2, h3, h4]
  generalize castN K (k + 3) = c3
  generalize castN K (k + 4) = c4
  generalize cv K a a (k + 2) = T0
  generalize cv K a a (k + 3) = T1
  generalize cv K a a (k + 4) = T2
  generalize al K a k = a0
  generalize al K a (k + 1) = a1
  generalize al K a (k + 2) = a2
  generalize cv K (ea K a) (ea K a) (k + 2) = E0
  generalize cv K (ea K a) (ea K a) (k + 3) = E1
  generalize cv K (ea K a) (ea K a) (k + 4) = E2
  lib_ring

/-- The t-coefficient: L1 = 2 e_(n+1) D0 − (n+2) T_n T_(n+2) + P2 (n = k+2, e_(n+1) = tri (k+3)). -/
theorem l1_eq (a : Nat → R) (k : Nat) :
    K.add (K.mul (K.add (castN K (k + 3)) (castN K (k + 3))) (K.mul (cv K a a (k + 3)) (al K a (k + 1))))
      (K.neg (K.mul (castN K (k + 4)) (K.add (K.mul (cv K a a (k + 2)) (al K a (k + 2))) (K.mul (al K a k) (cv K a a (k + 4))))))
    = K.add (K.add (K.mul (K.add (castN K (tri (k + 3))) (castN K (tri (k + 3))))
          (K.add (K.mul (castN K (k + 3)) (K.mul (cv K a a (k + 3)) (cv K a a (k + 3))))
            (K.neg (K.mul (castN K (k + 4)) (K.mul (cv K a a (k + 2)) (cv K a a (k + 4)))))))
        (K.neg (K.mul (castN K (k + 4)) (K.mul (cv K a a (k + 2)) (cv K a a (k + 4))))))
      (K.add (K.mul (castN K (k + 4)) (K.add (K.mul (cv K a a (k + 2)) (cv K (db K a) (db K a) (k + 2)))
          (K.mul (cv K a a (k + 4)) (cv K (db K a) (db K a) k))))
        (K.neg (K.mul (K.add (castN K (k + 3)) (castN K (k + 3))) (K.mul (cv K a a (k + 3)) (cv K (db K a) (db K a) (k + 1)))))) := by
  unfold al
  have e3 : castN K (tri (k + 3)) = K.add (castN K (tri (k + 2))) (castN K (k + 3)) := castN_add K (tri (k + 2)) (k + 3)
  have e4 : castN K (tri (k + 4)) = K.add (K.add (castN K (tri (k + 2))) (castN K (k + 3))) (castN K (k + 4)) := by
    rw [show tri (k + 4) = tri (k + 2) + (k + 3) + (k + 4) from rfl, castN_add K, castN_add K]
  have f4 : castN K (k + 4) = K.add K.one (castN K (k + 3)) := rfl
  rw [show k + 1 + 2 = k + 3 from rfl, show k + 2 + 2 = k + 4 from rfl, e3, e4, f4]
  generalize castN K (tri (k + 2)) = e2
  generalize castN K (k + 3) = c3
  lib_ring

end LibLigPerturbQ

#print axioms LibLigPerturbQ.self_quad
#print axioms LibLigPerturbQ.defect_q
#print axioms LibLigPerturbQ.l1_eq
