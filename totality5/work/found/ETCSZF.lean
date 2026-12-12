/-
  T209 slice L3a. found/ETCSZF — the line between the set-theoretic point
  (Aczel's V, Mac Lane / Z, T163) and the topos point (setoids, T92/T107).
  * El : V → setoids (the elements of a set, with bisimilarity).
  * Power sets agree: El (P a) ≅ Ω^(El a) (the core's power object) as
    setoids, by explicit maps both ways — the set-theoretic power set is
    the topos power object.  (Products, exponentials of El's and the
    converse interpretation ETCS → Mac Lane are the next slices.)

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: impredicative Prop (the index type a.I → Prop of P a).
-/
import found.IZF
import found.Core

namespace Found

namespace ETCSZF

open WF Core

def El (a : V.{0}) : Setd.{0} :=
  ⟨a.I, fun i j => Eq' (a.f i) (a.f j), fun _ => eq_refl _, fun h => eq_symm _ _ h,
   fun h k => eq_trans _ _ _ h k⟩

/-- the predicate on El a named by an element of P a -/
def F (a : V.{0}) : SHom (El (IZF.power a)) (power (El a)) where
  fn P := ⟨fun i => ⟨Mem (a.f i) ((IZF.power a).f P)⟩,
    fun e => ⟨fun m => mem_resp_left e m, fun m => mem_resp_left (eq_symm _ _ e) m⟩⟩
  resp e _ := ⟨fun m => mem_resp_right m e, fun m => mem_resp_right m (eq_symm _ _ e)⟩

def G (a : V.{0}) : SHom (power (El a)) (El (IZF.power a)) where
  fn φ := fun i => (φ.fn i).down
  resp e :=
    ⟨fun ⟨i, hi⟩ => ⟨⟨i, (e i).mp hi⟩, eq_refl _⟩,
     fun ⟨i, hi⟩ => ⟨⟨i, (e i).mpr hi⟩, eq_refl _⟩⟩

/-- G ∘ F ≈ id on El (P a) -/
theorem GF (a : V.{0}) (P : (El (IZF.power a)).car) : (El (IZF.power a)).eqv ((G a).fn ((F a).fn P)) P := by
  show Eq' (V.sup {i // Mem (a.f i) ((IZF.power a).f P)} (fun p => a.f p.val)) (V.sup {i // P i} (fun p => a.f p.val))
  exact ⟨fun ⟨i, ⟨⟨j, hj⟩, e⟩⟩ => ⟨⟨j, hj⟩, e⟩,
         fun ⟨j, hj⟩ => ⟨⟨j, ⟨⟨j, hj⟩, eq_refl _⟩⟩, eq_refl _⟩⟩

/-- F ∘ G ≈ id on Ω^(El a) -/
theorem FG (a : V.{0}) (φ : (power (El a)).car) : (power (El a)).eqv ((F a).fn ((G a).fn φ)) φ := fun i =>
  ⟨fun ⟨⟨_, hj⟩, e⟩ => (φ.resp (eq_symm _ _ e)).mp hj,
   fun hi => ⟨⟨i, hi⟩, eq_refl _⟩⟩

theorem power_iso (a : V.{0}) : Iso' (El (IZF.power a)) (power (El a)) :=
  ⟨F a, G a, GF a, FG a⟩

end ETCSZF

end Found

#print axioms Found.ETCSZF.GF
#print axioms Found.ETCSZF.FG
#print axioms Found.ETCSZF.power_iso
