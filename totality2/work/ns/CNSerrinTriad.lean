/-
  ns/CNSerrinTriad.lean — T37 cycle 257 (goal G11): Prodi–Serrin for a Crank–Nicolson Galerkin run with the
  transfer bound derived from the triad sum.

  Lean 4 core plus ns/CNSerrin, ns/TransferBound, ns/SignedSum. As CNSerrin.cn_serrin with c = 1, except that the
  hypothesis hT is replaced, at every time t, by the triad data: magnitudes a_t ≥ 0 (X_t = Σ a_t, the Wiener
  norm), b_t with Σ b_t² = ρ_t², c_t with Σ_q c_t(σ(p,q))² ≤ σ_t² for every p, X_tρ_tσ_t ≠ 0, and the domination
  T_t² ≤ (Σ_p a_p Σ_q b_q c_{σ(p,q)})² of the transfer T_t = Σ_i w_i s_i N_{t,i} (SignedSum.signed_sum when T_t is a
  sum of terms dominated termwise). Then
      Z_N (1 − S_N)² ≤ Z_0,   S_N = Σ_{t<N} h X_t²/(2ν)                                   (cn_serrin_triad)
-/
import ns.CNSerrin
import ns.SignedSum

namespace CNSerrinTriad
open DetChain NSChain LibRing LibCS LibGron LibOF SerrinSum EnstrophyStep CNSerrin TransferBound

variable {R : Type} (K : CRing R) {I : Type}

theorem cn_serrin_triad (P : Pos K) (F : OF K P) (w k : I → R) (a Nn : Nat → I → R) (X ρ σ : Nat → R) (h ν : R)
    (l : List I) (A B C : Nat → I → R) (σf : Nat → I → I → I) (lt : Nat → List I)
    (hw : ∀ i, P.nn (w i)) (hh : P.nn h) (hν : P.nn ν) (hν0 : K.add ν ν ≠ K.zero)
    (h4 : K.add (K.add ν ν) (K.add ν ν) ≠ K.zero)
    (step : ∀ t i, sub K (a (t + 1) i) (a t i)
      = K.mul h (K.add (K.neg (K.mul ν (K.mul (k i) (K.add (a (t + 1) i) (a t i))))) (Nn t i)))
    (hσ : ∀ t, K.mul (σ t) (σ t)
      = lsum K (fun i => K.mul (w i) (K.mul (k i) (K.mul (K.add (a (t + 1) i) (a t i)) (K.add (a (t + 1) i) (a t i))))) l)
    (hρ : ∀ t, K.mul (ρ t) (ρ t) = lsum K (fun i => K.mul (w i) (K.mul (K.add (a (t + 1) i) (a t i)) (K.add (a (t + 1) i) (a t i)))) l)
    -- triad data at every time
    (hA : ∀ t i, P.nn (A t i)) (hX : ∀ t, X t = lsum K (A t) (lt t))
    (hB : ∀ t, K.mul (ρ t) (ρ t) = lsum K (fun q => K.mul (B t q) (B t q)) (lt t))
    (hC : ∀ t p, le K P (lsum K (fun q => K.mul (C t (σf t p q)) (C t (σf t p q))) (lt t)) (K.mul (σ t) (σ t)))
    (hXn : ∀ t, P.nn (X t)) (hρn : ∀ t, P.nn (ρ t)) (hσn : ∀ t, P.nn (σ t))
    (h0 : ∀ t, K.mul (K.mul (X t) (ρ t)) (σ t) ≠ K.zero)
    (hdom : ∀ t, le K P
      (K.mul (lsum K (fun i => K.mul (w i) (K.mul (K.add (a (t + 1) i) (a t i)) (Nn t i))) l)
             (lsum K (fun i => K.mul (w i) (K.mul (K.add (a (t + 1) i) (a t i)) (Nn t i))) l))
      (K.mul (lsum K (fun p => K.mul (A t p) (lsum K (fun q => K.mul (B t q) (C t (σf t p q))) (lt t))) (lt t))
             (lsum K (fun p => K.mul (A t p) (lsum K (fun q => K.mul (B t q) (C t (σf t p q))) (lt t))) (lt t))))
    (hb1 : ∀ t, P.nn (sub K K.one (bk K P F h K.one ν X t)))
    (N : Nat) (hS : P.nn (sub K K.one (sumA K (bk K P F h K.one ν X) N))) :
    le K P (K.mul (Zw K w (a N) l) (K.mul (sub K K.one (sumA K (bk K P F h K.one ν X) N))
      (sub K K.one (sumA K (bk K P F h K.one ν X) N)))) (Zw K w (a 0) l) :=
  cn_serrin K P F w k a Nn X ρ σ h K.one ν l hw hh hν hν0 h4 step hσ hρ
    (fun t => transfer_bound K P F (A t) (B t) (C t) (σf t) (lt t) _ h (X t) (ρ t) (σ t) hh (hA t) (hX t) (hB t)
      (hC t) (hXn t) (hρn t) (hσn t) (h0 t) (hdom t))
    hb1 N hS

end CNSerrinTriad

#print axioms CNSerrinTriad.cn_serrin_triad
