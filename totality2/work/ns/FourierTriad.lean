/-
  ns/FourierTriad.lean — T37 cycle 273 (goal G15): the termwise triad bounds of TriadDom for Fourier–Galerkin triads.

  Lean 4 core plus ns/TriadDom, ns/TriadBound (triad_sq_bound), ns/LocalContAgmon (toCone, le_of_Le). One triad term
  t = (u_p·k_q)(v_q·w_r) with magnitudes A² = u·u, B² = (k·k)(v·v), C² = w·w satisfies t² ≤ (A·(B·C))²
  (triad_term), so cn_serrin_triad_terms applies with the vectors of the run (cn_serrin_fourier):
      Z_N (1 − S_N)² ≤ Z_0,  S_N = Σ_{t<N} h X_t²/(2ν),  X_t = Σ_p A_{t,p}
  given the triad expansion of the transfer, the magnitude identities, and the non-vanishing hypotheses.
-/
import ns.TriadDom
import ns.TriadBound
import ns.TriadDomEps

namespace FourierTriad
open DetChain NSChain LibRing LibCS LibGron LibOF SerrinSum EnstrophyStep CNSerrin TransferBound SignedSum
  LocalContAgmon
open CFKernel (V dot)

variable {R : Type} (K : CRing R) {I : Type}

/-- **One Fourier triad term against its magnitudes.** -/
theorem triad_term (P : Pos K) (u k v w : V R) (A B C : R) (hA : K.mul A A = dot K u u)
    (hB : K.mul B B = K.mul (dot K k k) (dot K v v)) (hC : K.mul C C = dot K w w) :
    le K P (K.mul (K.mul (dot K u k) (dot K v w)) (K.mul (dot K u k) (dot K v w)))
      (K.mul (K.mul A (K.mul B C)) (K.mul A (K.mul B C))) := by
  have s := le_of_Le K P _ _ (TriadBound.triad_sq_bound K (toCone K P) u k v w)
  rw [show K.mul (K.mul (dot K u k) (dot K v w)) (K.mul (dot K u k) (dot K v w))
      = K.mul (K.mul (dot K u k) (dot K u k)) (K.mul (dot K v w) (dot K v w)) by lib_ring,
    show K.mul (K.mul A (K.mul B C)) (K.mul A (K.mul B C)) = K.mul (K.mul A A) (K.mul (K.mul B B) (K.mul C C)) by lib_ring,
    hA, hB, hC,
    show K.mul (dot K u u) (K.mul (K.mul (dot K k k) (dot K v v)) (dot K w w))
      = K.mul (K.mul (dot K u u) (dot K k k)) (K.mul (dot K v v) (dot K w w)) by lib_ring]
  exact s

/-- **Prodi–Serrin for a CN Fourier–Galerkin run, triads written out.** -/
theorem cn_serrin_fourier (P : Pos K) (F : OF K P) (w k : I → R) (a Nn : Nat → I → R) (X ρ σ : Nat → R) (h ν : R)
    (l : List I) (A B C : Nat → I → R) (σf : Nat → I → I → I) (lt : Nat → List I)
    (U Kv Vv W : Nat → I → V R)
    (hw : ∀ i, P.nn (w i)) (hh : P.nn h) (hν : P.nn ν) (hν0 : K.add ν ν ≠ K.zero)
    (h4 : K.add (K.add ν ν) (K.add ν ν) ≠ K.zero)
    (step : ∀ t i, sub K (a (t + 1) i) (a t i)
      = K.mul h (K.add (K.neg (K.mul ν (K.mul (k i) (K.add (a (t + 1) i) (a t i))))) (Nn t i)))
    (hσ : ∀ t, K.mul (σ t) (σ t)
      = lsum K (fun i => K.mul (w i) (K.mul (k i) (K.mul (K.add (a (t + 1) i) (a t i)) (K.add (a (t + 1) i) (a t i))))) l)
    (hρ : ∀ t, K.mul (ρ t) (ρ t) = lsum K (fun i => K.mul (w i) (K.mul (K.add (a (t + 1) i) (a t i)) (K.add (a (t + 1) i) (a t i)))) l)
    (hA : ∀ t i, P.nn (A t i)) (hBn : ∀ t i, P.nn (B t i)) (hCn : ∀ t i, P.nn (C t i))
    (hX : ∀ t, X t = lsum K (A t) (lt t))
    (hB : ∀ t, K.mul (ρ t) (ρ t) = lsum K (fun q => K.mul (B t q) (B t q)) (lt t))
    (hC : ∀ t p, le K P (lsum K (fun q => K.mul (C t (σf t p q)) (C t (σf t p q))) (lt t)) (K.mul (σ t) (σ t)))
    (hXn : ∀ t, P.nn (X t)) (hρn : ∀ t, P.nn (ρ t)) (hσn : ∀ t, P.nn (σ t))
    (h0 : ∀ t, K.mul (K.mul (X t) (ρ t)) (σ t) ≠ K.zero)
    -- Fourier triads: transfer = Σ_p Σ_q (U_p·Kv_q)(Vv_q·W_{σ(p,q)}), magnitudes
    (hexp : ∀ t, lsum K (fun i => K.mul (w i) (K.mul (K.add (a (t + 1) i) (a t i)) (Nn t i))) l
      = lsum K (fun p => lsum K (fun q => K.mul (dot K (U t p) (Kv t q)) (dot K (Vv t q) (W t (σf t p q)))) (lt t)) (lt t))
    (hAA : ∀ t p, K.mul (A t p) (A t p) = dot K (U t p) (U t p))
    (hBB : ∀ t q, K.mul (B t q) (B t q) = K.mul (dot K (Kv t q) (Kv t q)) (dot K (Vv t q) (Vv t q)))
    (hCC : ∀ t r, K.mul (C t r) (C t r) = dot K (W t r) (W t r))
    (hA0 : ∀ t p, A t p ≠ K.zero) (hBC0 : ∀ t p q, K.mul (B t q) (C t (σf t p q)) ≠ K.zero)
    (hb1 : ∀ t, P.nn (sub K K.one (bk K P F h K.one ν X t)))
    (N : Nat) (hS : P.nn (sub K K.one (sumA K (bk K P F h K.one ν X) N))) :
    le K P (K.mul (Zw K w (a N) l) (K.mul (sub K K.one (sumA K (bk K P F h K.one ν X) N))
      (sub K K.one (sumA K (bk K P F h K.one ν X) N)))) (Zw K w (a 0) l) :=
  TriadDom.cn_serrin_triad_terms K P F w k a Nn X ρ σ h ν l A B C σf lt
    (fun t p q => K.mul (dot K (U t p) (Kv t q)) (dot K (Vv t q) (W t (σf t p q))))
    hw hh hν hν0 h4 step hσ hρ hA hBn hCn hX hB hC hXn hρn hσn h0 hexp hA0 hBC0
    (fun t p q => triad_term K P (U t p) (Kv t q) (Vv t q) (W t (σf t p q)) (A t p) (B t q) (C t (σf t p q))
      (hAA t p) (hBB t q) (hCC t _))
    hb1 N hS

/-- **The same with ε-shifted magnitudes: no non-vanishing hypothesis on A, B, C.** -/
theorem cn_serrin_fourier_eps (P : Pos K) (F : OF K P) (w k : I → R) (a Nn : Nat → I → R) (X ρ σ : Nat → R) (h ν : R)
    (l : List I) (A B C : Nat → I → R) (σf : Nat → I → I → I) (lt : Nat → List I)
    (U Kv Vv W : Nat → I → V R)
    (hw : ∀ i, P.nn (w i)) (hh : P.nn h) (hν : P.nn ν) (hν0 : K.add ν ν ≠ K.zero)
    (h4 : K.add (K.add ν ν) (K.add ν ν) ≠ K.zero)
    (step : ∀ t i, sub K (a (t + 1) i) (a t i)
      = K.mul h (K.add (K.neg (K.mul ν (K.mul (k i) (K.add (a (t + 1) i) (a t i))))) (Nn t i)))
    (hσ : ∀ t, K.mul (σ t) (σ t)
      = lsum K (fun i => K.mul (w i) (K.mul (k i) (K.mul (K.add (a (t + 1) i) (a t i)) (K.add (a (t + 1) i) (a t i))))) l)
    (hρ : ∀ t, K.mul (ρ t) (ρ t) = lsum K (fun i => K.mul (w i) (K.mul (K.add (a (t + 1) i) (a t i)) (K.add (a (t + 1) i) (a t i)))) l)
    (hA : ∀ t i, P.nn (A t i)) (hBn : ∀ t i, P.nn (B t i)) (hCn : ∀ t i, P.nn (C t i))
    (e : R) (he : P.nn e) (he0 : e ≠ K.zero)
    (hX : ∀ t, X t = lsum K (fun p => K.add (A t p) e) (lt t))
    (hB : ∀ t, K.mul (ρ t) (ρ t) = lsum K (fun q => K.mul (K.add (B t q) e) (K.add (B t q) e)) (lt t))
    (hC : ∀ t p, le K P (lsum K (fun q => K.mul (K.add (C t (σf t p q)) e) (K.add (C t (σf t p q)) e)) (lt t)) (K.mul (σ t) (σ t)))
    (hXn : ∀ t, P.nn (X t)) (hρn : ∀ t, P.nn (ρ t)) (hσn : ∀ t, P.nn (σ t))
    (h0 : ∀ t, K.mul (K.mul (X t) (ρ t)) (σ t) ≠ K.zero)
    -- Fourier triads: transfer = Σ_p Σ_q (U_p·Kv_q)(Vv_q·W_{σ(p,q)}), magnitudes
    (hexp : ∀ t, lsum K (fun i => K.mul (w i) (K.mul (K.add (a (t + 1) i) (a t i)) (Nn t i))) l
      = lsum K (fun p => lsum K (fun q => K.mul (dot K (U t p) (Kv t q)) (dot K (Vv t q) (W t (σf t p q)))) (lt t)) (lt t))
    (hAA : ∀ t p, K.mul (A t p) (A t p) = dot K (U t p) (U t p))
    (hBB : ∀ t q, K.mul (B t q) (B t q) = K.mul (dot K (Kv t q) (Kv t q)) (dot K (Vv t q) (Vv t q)))
    (hCC : ∀ t r, K.mul (C t r) (C t r) = dot K (W t r) (W t r))
    (hb1 : ∀ t, P.nn (sub K K.one (bk K P F h K.one ν X t)))
    (N : Nat) (hS : P.nn (sub K K.one (sumA K (bk K P F h K.one ν X) N))) :
    le K P (K.mul (Zw K w (a N) l) (K.mul (sub K K.one (sumA K (bk K P F h K.one ν X) N))
      (sub K K.one (sumA K (bk K P F h K.one ν X) N)))) (Zw K w (a 0) l) :=
  CNSerrinTriad.cn_serrin_triad K P F w k a Nn X ρ σ h ν l (fun t p => K.add (A t p) e) (fun t q => K.add (B t q) e)
    (fun t r => K.add (C t r) e) σf lt hw hh hν hν0 h4 step hσ hρ (fun t p => P.nn_add _ _ (hA t p) he) hX hB hC
    hXn hρn hσn h0
    (fun t => by
      rw [hexp t]
      exact TriadDomEps.triad_dom_eps K P F (A t) (B t) (C t) (σf t)
        (fun p q => K.mul (dot K (U t p) (Kv t q)) (dot K (Vv t q) (W t (σf t p q)))) (lt t) _ e rfl
        (hA t) (hBn t) (hCn t) he he0
        (fun p q => triad_term K P (U t p) (Kv t q) (Vv t q) (W t (σf t p q)) (A t p) (B t q) (C t (σf t p q))
          (hAA t p) (hBB t q) (hCC t _)))
    hb1 N hS

end FourierTriad

#print axioms FourierTriad.triad_term
#print axioms FourierTriad.cn_serrin_fourier
#print axioms FourierTriad.cn_serrin_fourier_eps
