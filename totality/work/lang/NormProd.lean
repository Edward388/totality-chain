/-
  lang/NormProd — the Trager norm is the product of the conjugates, up to the Vandermonde determinant (LGL
  P2d-0, T4, splitting ring). Let K0 = S[y]/(G), G = h ++ [1] of degree m, φ : S → B a ring map and b_0, …, b_(m−1)
  roots of G in B, with conjugates σ_k : K0 → B (lang/QuotEval, θ ↦ b_k) and V the Vandermonde matrix (b_k^j).
  Then the columns of φ(T_g) applied to V_k give σ_k(g) V_k, so by DetMulN.det_mul
      φ(N(g)) · det V = Π_k σ_k(g) · det V.                                                   (norm_prod)
  When det V = Π_(i<k) (b_k − b_i) (lang/VandN) is a unit (distinct roots in a splitting ring), N(g) = Π σ_k(g).
    prodT, scale_at, add_one_comm, scale_all, sig_ssum, sig_pw, col_conj, norm_prod
  Lean 4 core plus lang/QuotEval, lang/VandN, lang/NormMap; proofs by hand (lib_ring), no axioms.
-/
import lang.QuotEval
import lang.VandN
import lang.NormMap

namespace NormProd

open DetChain DetN
open LibPoly (ev)
open Found.Mot55 (RHom mapCol mapC det_map)
open Found.Mot60 (ZTest)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open MulMat (colsF len_colsF coord pwQ Tcol)
open NormScalar (peq_cols2)
open NormDvd (pw)
open VandN (sumT sumT_congr sumT_mul comb_sum)
open QuotEval (sigma sigH sig_theta sig_iota)

/-- Π_(k<t) c_k. -/
def prodT {T : Type} (L : CRing T) : Nat → (Nat → T) → T
  | 0, _ => L.one
  | t + 1, c => L.mul (c 0) (prodT L t (shc c))

section scale
variable {T : Type} (L : CRing T)

theorem scale_at (n : Nat) (P Q : List (Nat → T)) (u : Nat → T) (a : T) (hl : (P ++ u :: Q).length = n) :
    det L n (P ++ (fun r => L.mul a (u r)) :: Q) = L.mul a (det L n (P ++ u :: Q)) := by
  have e : PeqB n (P ++ (fun r => L.mul a (u r)) :: Q) (P ++ clin L a u L.zero u :: Q) :=
    peq_app n P P _ _ (peq_refl n P) ⟨fun r _ => by
      show L.mul a (u r) = L.add (L.mul a (u r)) (L.mul L.zero (u r))
      lib_ring, peq_refl n Q⟩
  rw [det_congr L n _ _ e, det_lin L n P Q u u a L.zero hl]
  lib_ring

theorem add_one_comm (a : Nat) : ∀ t : Nat, a + 1 + t = a + (t + 1)
  | 0 => rfl
  | t + 1 => congrArg Nat.succ (add_one_comm a t)

theorem scale_all (n : Nat) : ∀ (t : Nat) (P : List (Nat → T)) (c : Nat → T) (F : Nat → Nat → T),
    P.length + t = n →
    det L n (P ++ colsF (fun k j => L.mul (c k) (F k j)) t) = L.mul (prodT L t c) (det L n (P ++ colsF F t))
  | 0, _, _, _, _ => (L.one_mul _).symm
  | t + 1, P, c, F, hl => by
    have hl1 : (P ++ F 0 :: colsF (fun k j => L.mul (c (k + 1)) (F (k + 1) j)) t).length = n := by
      rw [len_app']
      exact (congrArg (P.length + ·) (congrArg (· + 1) (len_colsF t _))).trans hl
    have ih : det L n ((P ++ [F 0]) ++ colsF (fun k j => L.mul (shc c k) (F (k + 1) j)) t)
        = L.mul (prodT L t (shc c)) (det L n ((P ++ [F 0]) ++ colsF (fun k => F (k + 1)) t)) :=
      scale_all n t (P ++ [F 0]) (shc c) (fun k => F (k + 1))
        ((congrArg (· + t) (len_app' P [F 0])).trans ((add_one_comm P.length t).trans hl))
    show det L n (P ++ (fun j => L.mul (c 0) (F 0 j)) :: colsF (fun k j => L.mul (c (k + 1)) (F (k + 1) j)) t)
      = L.mul (L.mul (c 0) (prodT L t (shc c))) (det L n (P ++ F 0 :: colsF (fun k => F (k + 1)) t))
    rw [scale_at L n P _ (F 0) (c 0) hl1]
    have e1 : P ++ F 0 :: colsF (fun k j => L.mul (c (k + 1)) (F (k + 1) j)) t
        = (P ++ [F 0]) ++ colsF (fun k j => L.mul (shc c k) (F (k + 1) j)) t := (app_assoc' P [F 0] _).symm
    have e2 : P ++ F 0 :: colsF (fun k => F (k + 1)) t = (P ++ [F 0]) ++ colsF (fun k => F (k + 1)) t :=
      (app_assoc' P [F 0] _).symm
    rw [e1, e2, ih]
    lib_ring
end scale

variable {S B : Type} (K : CRing S) (Z : ZTest K) (L : CRing B) (φ : RHom K L) (h : List S)

/-- σ(Σ ι(f_s) θ^s) = Σ b^s φ(f_s). -/
theorem sig_ssum (b : B) (hb : ev L ((h ++ [K.one]).map φ.f) b = L.zero) : ∀ (t : Nat) (f : Nat → S),
    (sigH K Z L φ h b hb).f (MulMat.Ssum K Z h t f) = sumT L t (fun l => L.mul (pw L b l) (φ.f (f l)))
  | 0, _ => (sigH K Z L φ h b hb).zero
  | t + 1, f => by
    show (sigH K Z L φ h b hb).f ((qRing K Z h).add ((iota K Z h).f (f 0))
        ((qRing K Z h).mul (theta K Z h) (MulMat.Ssum K Z h t (shc f))))
      = L.add (L.mul L.one (φ.f (f 0))) (sumT L t (fun l => L.mul (pw L b (l + 1)) (φ.f (f (l + 1)))))
    rw [(sigH K Z L φ h b hb).add, (sigH K Z L φ h b hb).mul]
    show L.add (sigma K Z L φ h b ((iota K Z h).f (f 0))) (L.mul (sigma K Z L φ h b (theta K Z h))
        ((sigH K Z L φ h b hb).f (MulMat.Ssum K Z h t (shc f)))) = _
    rw [sig_iota K Z L φ h b hb, sig_theta K Z L φ h b hb, sig_ssum b hb t (shc f)]
    have e : sumT L t (fun l => L.mul (pw L b (l + 1)) (φ.f (f (l + 1))))
        = L.mul b (sumT L t (fun l => L.mul (pw L b l) (φ.f (shc f l)))) := by
      rw [← sumT_mul]
      exact sumT_congr L t _ _ (fun l => by
        show L.mul (L.mul (pw L b l) b) (φ.f (f (l + 1))) = L.mul b (L.mul (pw L b l) (φ.f (f (l + 1))))
        lib_ring)
    rw [e]
    lib_ring

/-- **column k of φ(T_g) V is σ_k(g) V_k.** -/
theorem col_conj (b : B) (hb : ev L ((h ++ [K.one]).map φ.f) b = L.zero) (g : QT K Z h) (j : Nat) :
    DetMulN.mulC L (mapC K L φ (MulMat.TM K Z h g)) (fun i => pw L b i) j
      = L.mul ((sigH K Z L φ h b hb).f g) (pw L b j) := by
  have e1 : (sigH K Z L φ h b hb).f ((qRing K Z h).mul g (pwQ K Z h j)) = L.mul ((sigH K Z L φ h b hb).f g) (pw L b j) := by
    rw [(sigH K Z L φ h b hb).mul]
    exact congrArg (L.mul _) ((NormMap.pw_map (qRing K Z h) L (sigH K Z L φ h b hb) (theta K Z h) j).trans
      (congrArg (fun u => pw L u j) (sig_theta K Z L φ h b hb)))
  have e2 := congrArg (sigH K Z L φ h b hb).f (MulMat.expand K Z h ((qRing K Z h).mul g (pwQ K Z h j)))
  rw [sig_ssum K Z L φ h b hb] at e2
  show comb L (zipL (DetMulN.vals (mapC K L φ (colsF (Tcol K Z h g) h.length)).length (fun i => pw L b i))
    (mapC K L φ (colsF (Tcol K Z h g) h.length))) j = _
  rw [NormMap.map_colsF K L φ h.length, len_colsF, comb_sum]
  exact e2.trans e1

/-- **φ(N(g)) · det V = Π_k σ_k(g) · det V.** -/
theorem norm_prod (b : Nat → B) (hb : ∀ k, ev L ((h ++ [K.one]).map φ.f) (b k) = L.zero) (g : QT K Z h) :
    L.mul (φ.f (MulMat.normQ K Z h g)) (det L h.length (colsF (fun k j => pw L (b k) j) h.length))
      = L.mul (prodT L h.length (fun k => (sigH K Z L φ h (b k) (hb k)).f g))
          (det L h.length (colsF (fun k j => pw L (b k) j) h.length)) := by
  have hm := DetMulN.det_mul L h.length (mapC K L φ (MulMat.TM K Z h g)) (colsF (fun k j => pw L (b k) j) h.length)
    ((len_map' _ _).trans (len_colsF _ _)) (len_colsF _ _)
  rw [VandN.map_colsG, det_congr L h.length _ _ (peq_cols2 h.length h.length
    (fun k => DetMulN.mulC L (mapC K L φ (MulMat.TM K Z h g)) (fun j => pw L (b k) j))
    (fun k j => L.mul ((sigH K Z L φ h (b k) (hb k)).f g) (pw L (b k) j))
    (fun k j _ _ => col_conj K Z L φ h (b k) (hb k) g j)), ← det_map K L φ h.length] at hm
  have hs : det L h.length (colsF (fun k j => L.mul ((sigH K Z L φ h (b k) (hb k)).f g) (pw L (b k) j)) h.length)
      = L.mul (prodT L h.length (fun k => (sigH K Z L φ h (b k) (hb k)).f g))
          (det L h.length (colsF (fun k j => pw L (b k) j) h.length)) :=
    scale_all L h.length h.length [] (fun k => (sigH K Z L φ h (b k) (hb k)).f g)
      (fun k j => pw L (b k) j) (Nat.zero_add _)
  rw [hs] at hm
  exact hm.symm

end NormProd

#print axioms NormProd.scale_at
#print axioms NormProd.add_one_comm
#print axioms NormProd.scale_all
#print axioms NormProd.sig_ssum
#print axioms NormProd.col_conj
#print axioms NormProd.norm_prod
