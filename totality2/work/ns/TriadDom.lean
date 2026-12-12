/-
  ns/TriadDom.lean — T37 cycle 272 (goal G14): the domination hypothesis hdom of CNSerrinTriad from termwise triad
  bounds, every ordered field.

  Lean 4 core plus ns/SignedSum (signed_sum, prod_ne, sum_ne), ns/CNSerrinTriad, NSChain (lsum_mul_left).
    triad_dom        T = Σ_p Σ_q t(p,q),  t(p,q)² ≤ (A_p · B_q C_{σ(p,q)})²,  A, B, C ≥ 0, A_p ≠ 0, B_q C_{σ(p,q)} ≠ 0
                     ⇒  T² ≤ (Σ_p A_p Σ_q B_q C_{σ(p,q)})²        (inner and outer signed_sum)
    cn_serrin_triad_terms   CNSerrinTriad.cn_serrin_triad with hdom replaced by the triad expansion of the transfer
                     and the termwise bounds (TriadBound.triad_sq_bound gives them for Fourier triads).
-/
import ns.CNSerrinTriad

namespace TriadDom
open DetChain NSChain LibRing LibCS LibGron LibOF SerrinSum EnstrophyStep CNSerrin TransferBound SignedSum

variable {R : Type} (K : CRing R) {I : Type}

theorem le_refl_sq (P : Pos K) (x : R) : le K P (K.mul x x) (K.mul x x) := by
  unfold le; rw [show sub K (K.mul x x) (K.mul x x) = K.zero by lib_ring]; exact P.nn_zero

/-- **Domination from termwise triad bounds.** -/
theorem triad_dom (P : Pos K) (F : OF K P) (A B C : I → R) (σf : I → I → I) (t : I → I → R) (l : List I) (T : R)
    (hT : T = lsum K (fun p => lsum K (t p) l) l)
    (hA : ∀ p, P.nn (A p)) (hB : ∀ q, P.nn (B q)) (hC : ∀ r, P.nn (C r))
    (hA0 : ∀ p, A p ≠ K.zero) (hBC0 : ∀ p q, K.mul (B q) (C (σf p q)) ≠ K.zero)
    (ht : ∀ p q, le K P (K.mul (t p q) (t p q))
      (K.mul (K.mul (A p) (K.mul (B q) (C (σf p q)))) (K.mul (A p) (K.mul (B q) (C (σf p q)))))) :
    le K P (K.mul T T)
      (K.mul (lsum K (fun p => K.mul (A p) (lsum K (fun q => K.mul (B q) (C (σf p q))) l)) l)
             (lsum K (fun p => K.mul (A p) (lsum K (fun q => K.mul (B q) (C (σf p q))) l)) l)) := by
  rw [hT]
  cases l with
  | nil => exact le_refl_sq K P _
  | cons j l' =>
    -- inner: (Σ_q t(p,q))² ≤ (A_p Σ_q B_q C)²
    have inner : ∀ p, le K P (K.mul (lsum K (t p) (j :: l')) (lsum K (t p) (j :: l')))
        (K.mul (K.mul (A p) (lsum K (fun q => K.mul (B q) (C (σf p q))) (j :: l')))
               (K.mul (A p) (lsum K (fun q => K.mul (B q) (C (σf p q))) (j :: l')))) := by
      intro p
      have s := signed_sum K P F (t p) (fun q => K.mul (A p) (K.mul (B q) (C (σf p q))))
        (fun q => P.nn_mul _ _ (hA p) (P.nn_mul _ _ (hB q) (hC _)))
        (fun q => prod_ne K P F _ _ (hA0 p) (hBC0 p q)) (ht p) (j :: l')
      rw [lsum_mul_left K (A p) (fun q => K.mul (B q) (C (σf p q))) (j :: l')] at s
      exact s
    have hS : ∀ p, P.nn (lsum K (fun q => K.mul (B q) (C (σf p q))) (j :: l')) := by
      intro p
      have g : ∀ l : List I, P.nn (lsum K (fun q => K.mul (B q) (C (σf p q))) l) := by
        intro l; induction l with
        | nil => exact P.nn_zero
        | cons x l ihl => exact P.nn_add _ _ (P.nn_mul _ _ (hB x) (hC _)) ihl
      exact g _
    have hS0 : ∀ p, lsum K (fun q => K.mul (B q) (C (σf p q))) (j :: l') ≠ K.zero := fun p =>
      sum_ne K P F (fun q => K.mul (B q) (C (σf p q))) (fun q => P.nn_mul _ _ (hB q) (hC _)) (hBC0 p) j l'
    exact signed_sum K P F (fun p => lsum K (t p) (j :: l'))
      (fun p => K.mul (A p) (lsum K (fun q => K.mul (B q) (C (σf p q))) (j :: l')))
      (fun p => P.nn_mul _ _ (hA p) (hS p)) (fun p => prod_ne K P F _ _ (hA0 p) (hS0 p)) inner (j :: l')

/-- **Prodi–Serrin for a CN Galerkin run from termwise triad bounds.** -/
theorem cn_serrin_triad_terms (P : Pos K) (F : OF K P) (w k : I → R) (a Nn : Nat → I → R) (X ρ σ : Nat → R) (h ν : R)
    (l : List I) (A B C : Nat → I → R) (σf : Nat → I → I → I) (lt : Nat → List I) (tt : Nat → I → I → R)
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
    -- the transfer as a triad sum, and the termwise bounds
    (hexp : ∀ t, lsum K (fun i => K.mul (w i) (K.mul (K.add (a (t + 1) i) (a t i)) (Nn t i))) l
      = lsum K (fun p => lsum K (tt t p) (lt t)) (lt t))
    (hA0 : ∀ t p, A t p ≠ K.zero) (hBC0 : ∀ t p q, K.mul (B t q) (C t (σf t p q)) ≠ K.zero)
    (htt : ∀ t p q, le K P (K.mul (tt t p q) (tt t p q))
      (K.mul (K.mul (A t p) (K.mul (B t q) (C t (σf t p q)))) (K.mul (A t p) (K.mul (B t q) (C t (σf t p q))))))
    (hb1 : ∀ t, P.nn (sub K K.one (bk K P F h K.one ν X t)))
    (N : Nat) (hS : P.nn (sub K K.one (sumA K (bk K P F h K.one ν X) N))) :
    le K P (K.mul (Zw K w (a N) l) (K.mul (sub K K.one (sumA K (bk K P F h K.one ν X) N))
      (sub K K.one (sumA K (bk K P F h K.one ν X) N)))) (Zw K w (a 0) l) :=
  CNSerrinTriad.cn_serrin_triad K P F w k a Nn X ρ σ h ν l A B C σf lt hw hh hν hν0 h4 step hσ hρ hA hX hB hC
    hXn hρn hσn h0
    (fun t => triad_dom K P F (A t) (B t) (C t) (σf t) (tt t) (lt t) _ (hexp t) (hA t) (hBn t) (hCn t) (hA0 t)
      (hBC0 t) (htt t))
    hb1 N hS

end TriadDom

#print axioms TriadDom.le_refl_sq
#print axioms TriadDom.triad_dom
#print axioms TriadDom.cn_serrin_triad_terms
