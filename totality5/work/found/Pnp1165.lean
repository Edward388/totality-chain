/-
  T330 piece 1165. found/Pnp1165 -- affine bounds and their closure (route (a)-2, PNP_MAP note 91
  (c): a step bound f of the input length L is affine-bounded when f L <= alpha L + beta for fixed
  alpha, beta; constants, the identity, sums, constant multiples, compositions with affine maps
  and anything below an affine-bounded function are affine-bounded; used to put the step bound of
  the diagonal simulator in the form a |x| + c without expanding it).

  LinB: the property. lin_const, lin_id, lin_aff, lin_add, lin_smul, lin_le, lin_comp: closure.
    * LinB, lin_const, lin_id, lin_aff, lin_add, lin_smul, lin_le, lin_comp.
  Written with ASCII forms only. CIC dependence: none.
-/
import lib.Semi

namespace Found.Pnp1165

def LinB (f : Nat -> Nat) : Prop := Exists fun al : Nat => Exists fun be : Nat => forall L, f L <= al * L + be

theorem lin_aff (al be : Nat) : LinB (fun L => al * L + be) := ⟨al, be, fun _ => Nat.le_refl _⟩

theorem e_const (c L : Nat) : c = 0 * L + c := by lib_nat

theorem e_id (L : Nat) : L = 1 * L + 0 := by lib_nat

theorem lin_const (c : Nat) : LinB (fun _ => c) :=
  ⟨0, c, fun L => Nat.le_of_eq (e_const c L)⟩

theorem lin_id : LinB (fun L => L) :=
  ⟨1, 0, fun L => Nat.le_of_eq (e_id L)⟩

theorem e_add (a1 b1 a2 b2 L : Nat) : a1 * L + b1 + (a2 * L + b2) = (a1 + a2) * L + (b1 + b2) := by lib_nat

theorem e_smul (k a b L : Nat) : k * (a * L + b) = (k * a) * L + k * b := by lib_nat

theorem lin_add (f g : Nat -> Nat) (hf : LinB f) (hg : LinB g) : LinB (fun L => f L + g L) := by
  obtain ⟨a1, b1, h1⟩ := hf
  obtain ⟨a2, b2, h2⟩ := hg
  exact ⟨a1 + a2, b1 + b2, fun L => Nat.le_trans (Nat.add_le_add (h1 L) (h2 L)) (Nat.le_of_eq (e_add a1 b1 a2 b2 L))⟩

theorem lin_smul (k : Nat) (f : Nat -> Nat) (hf : LinB f) : LinB (fun L => k * f L) := by
  obtain ⟨a, b, h⟩ := hf
  exact ⟨k * a, k * b, fun L => Nat.le_trans (Nat.mul_le_mul_left k (h L)) (Nat.le_of_eq (e_smul k a b L))⟩

theorem lin_le (f g : Nat -> Nat) (h : forall L, g L <= f L) (hf : LinB f) : LinB g := by
  obtain ⟨a, b, hb⟩ := hf
  exact ⟨a, b, fun L => Nat.le_trans (h L) (hb L)⟩

theorem e_comp (a b c d L : Nat) : a * (c * L + d) + b = (a * c) * L + (a * d + b) := by lib_nat

/-- An affine-bounded function of an affine-bounded argument, when the outer one is monotone. -/
theorem lin_comp (f g : Nat -> Nat) (mf : forall u v, u <= v -> f u <= f v) (hf : LinB f) (hg : LinB g) :
    LinB (fun L => f (g L)) := by
  obtain ⟨a, b, h1⟩ := hf
  obtain ⟨c, d, h2⟩ := hg
  exact ⟨a * c, a * d + b, fun L => Nat.le_trans (mf _ _ (h2 L))
    (Nat.le_trans (h1 _) (Nat.le_of_eq (e_comp a b c d L)))⟩

end Found.Pnp1165

#print axioms Found.Pnp1165.lin_aff
#print axioms Found.Pnp1165.lin_const
#print axioms Found.Pnp1165.lin_id
#print axioms Found.Pnp1165.lin_add
#print axioms Found.Pnp1165.lin_smul
#print axioms Found.Pnp1165.lin_le
#print axioms Found.Pnp1165.lin_comp
#print axioms Found.Pnp1165.e_const
#print axioms Found.Pnp1165.e_id
#print axioms Found.Pnp1165.e_add
#print axioms Found.Pnp1165.e_smul
#print axioms Found.Pnp1165.e_comp
