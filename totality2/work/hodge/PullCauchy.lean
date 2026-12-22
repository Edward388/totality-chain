/-
  hodge/PullCauchy.lean — HODGE goal HC-T3c0 (the pulled-back form term at a fixed point is Cauchy): for a term
  tau of a form and a point t of the simplex, if the coefficient sequence n => tau.coef(sigma(t) at n) is Cauchy
  (hodge/CoefCauchy) and every derivative entry of sigma at t is Cauchy, then n => pullTerm sigma tau t n
  (stmt/hodgef/Simplex) is Cauchy: the determinant factor by hodge/CauchyDet on the rows dz_I, conj dz_J.
    cauchy_gconj    conjugates of Cauchy numbers are Cauchy
    map_ev, rows_ev, map_app, mem_app_or, mem_map_ex
    pull_cauchy     the statement
  Lean 4 core plus hodge/CauchyDet. Proofs by hand.
-/
import hodge.CauchyDet

namespace PullCauchy
open Open.HodgeF LibRat Open.RQ LibCauchy

/-- **Conjugates of complex Cauchy numbers are Cauchy.** -/
theorem cauchy_gconj (z : CR) (hz : CauchyC z) : CauchyC (fun n => gconj (z n)) :=
  CauchyBr.cauchy_of _ (CauchyBr.cauchy_re z hz) (cauchy_neg ratR ratPos (CauchyBr.cauchy_im z hz))

theorem map_ev (g : Nat → CR) (n : Nat) : ∀ l : List Nat,
    (l.map g).map (fun f => f n) = l.map (fun b => g b n)
  | [] => rfl
  | b :: l => by
    show g b n :: (l.map g).map (fun f => f n) = g b n :: l.map (fun b => g b n)
    rw [map_ev g n l]

theorem rows_ev (G : Nat → Nat → CR) (d n : Nat) : ∀ I : List Nat,
    (I.map (fun j => (List.range d).map (G j))).map (fun r => r.map (fun f => f n))
      = I.map (fun j => (List.range d).map (fun b => G j b n))
  | [] => rfl
  | j :: I => by
    show ((List.range d).map (G j)).map (fun f => f n) :: (I.map (fun j => (List.range d).map (G j))).map
        (fun r => r.map (fun f => f n))
      = (List.range d).map (fun b => G j b n) :: I.map (fun j => (List.range d).map (fun b => G j b n))
    rw [map_ev (G j) n (List.range d), rows_ev G d n I]

theorem map_app {α β : Type} (f : α → β) : ∀ l1 l2 : List α, (l1 ++ l2).map f = l1.map f ++ l2.map f
  | [], _ => rfl
  | a :: l1, l2 => by
    show f a :: (l1 ++ l2).map f = f a :: (l1.map f ++ l2.map f)
    rw [map_app f l1 l2]

theorem mem_app_or {α : Type} {x : α} : ∀ (s t : List α), x ∈ s ++ t → x ∈ s ∨ x ∈ t
  | [], _, h => Or.inr h
  | _ :: s, t, h => by
    cases h with
    | head _ => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app_or s t h' with
      | inl hs => exact Or.inl (List.Mem.tail _ hs)
      | inr ht => exact Or.inr ht

/-- **The pulled-back term at a fixed point is Cauchy.** -/
theorem pull_cauchy (σ : SSimplex) (τ : FTerm) (t : List Q)
    (hcoef : CauchyC (fun n => τ.coef ((σ.map t).map (fun c => c n))))
    (hder : ∀ b j, CauchyC (nthD (σ.der b t) j zeroC)) :
    CauchyC (fun n => pullTerm σ τ t n) := by
  let G : Nat → Nat → CR := fun j b => nthD (σ.der b t) j zeroC
  let Gb : Nat → Nat → CR := fun j b => fun n => gconj (nthD (σ.der b t) j zeroC n)
  have hrows : ∀ r, r ∈ τ.I.map (fun j => (List.range σ.d).map (G j)) ++
      τ.J.map (fun j => (List.range σ.d).map (Gb j)) → ∀ f, f ∈ r → CauchyC f := by
    intro r hr f hf
    cases mem_app_or _ _ hr with
    | inl h =>
      obtain ⟨j, _, e⟩ := CauchyDet.mem_map_ex _ τ.I h
      rw [e] at hf
      obtain ⟨b, _, e2⟩ := CauchyDet.mem_map_ex _ (List.range σ.d) hf
      rw [e2]
      exact hder b j
    | inr h =>
      obtain ⟨j, _, e⟩ := CauchyDet.mem_map_ex _ τ.J h
      rw [e] at hf
      obtain ⟨b, _, e2⟩ := CauchyDet.mem_map_ex _ (List.range σ.d) hf
      rw [e2]
      exact cauchy_gconj _ (hder b j)
  have hd := CauchyDet.cauchy_det σ.d _ hrows
  refine CauchyDet.cauchy_congr _ _ (fun n => ?_) (CauchyOps.cauchy_gmul _ _ hcoef hd)
  show gmul (τ.coef ((σ.map t).map (fun c => c n)))
      (gdet σ.d ((τ.I.map (fun j => (List.range σ.d).map (G j)) ++
        τ.J.map (fun j => (List.range σ.d).map (Gb j))).map (fun r => r.map (fun f => f n))))
    = pullTerm σ τ t n
  rw [map_app, rows_ev G σ.d n τ.I, rows_ev Gb σ.d n τ.J]
  rfl

end PullCauchy

#print axioms PullCauchy.cauchy_gconj
#print axioms PullCauchy.map_ev
#print axioms PullCauchy.rows_ev
#print axioms PullCauchy.map_app
#print axioms PullCauchy.mem_app_or
#print axioms PullCauchy.pull_cauchy
