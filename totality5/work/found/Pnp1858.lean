/-
  T330 piece 1858. found/Pnp1858 -- record lists for all cone items at once (route (a)-2, PNP_MAP note
  91 progress 516, completeness step H9d1e25-7w): for each cone item i < n, recs_true (Pnp1857) gives
  a record list for node nthN L i + 1 from the true high parts. fin_choice (Pnp1852) makes them one
  function R of the item, read from a list with the default of 8 T zero fields of width W past its end,
  so every R i has 8 T fields of width W and the items below n pass their record checks (recs_cone).

  repF; len_repF, allW_repF, nthD_past, recs_cone.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1857
import found.Pnp1852
import found.Pnp1726
import found.Pnp1349

namespace Found.Pnp1858

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1653 (AllW)
open Found.Pnp1852 (nthD fin_choice)
open Found.Pnp1857 (RecT recs_true)

/-- n copies of the field f. -/
def repF (f : List Bool) : Nat -> List (List Bool)
  | 0 => []
  | n + 1 => f :: repF f n

theorem len_repF (f : List Bool) : forall n, (repF f n).length = n
  | 0 => rfl
  | n + 1 => congrArg (fun x => x + 1) (len_repF f n)

theorem allW_repF (W : Nat) (f : List Bool) (hf : f.length = W) : forall n, AllW W (repF f n)
  | 0 => trivial
  | n + 1 => ⟨hf, allW_repF W f hf n⟩

theorem nthD_past {A : Type} (d : A) : forall (l : List A) (i : Nat), l.length <= i -> nthD d l i = d
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => nthD_past d l i (Nat.le_of_succ_le_succ h)

theorem recs_cone (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W T : Nat) (c : Cfg) (V : Nat)
    (L : List Nat) (n : Nat) (lbF : Nat -> Nat -> List Bool) (hb : b <= pw 2 s) (h1 : 1 <= pw 2 s)
    (hW : s + 2 <= W) (hS : pw 2 s < pw 2 W)
    (hB : forall i v, beta mw xw p b (pw 2 s) c i v < pw 2 (s + W))
    (hL : forall ix, ix < n -> forall i, i < T -> binV (lbF ix i) <= pw 2 s) :
    Exists fun R : Nat -> List (List Bool) => (forall ix, (R ix).length = 8 * T) /\ (forall ix, AllW W (R ix)) /\
      forall ix, ix < n -> forall i, i < T -> RecT mw xw p b s W V c (Found.Pnp1726.nthN L ix + 1) (lbF ix) (R ix) i := by
  have d0 : (Found.Pnp1349.zsL W).length = W := Found.Pnp1349.len_zsL W
  obtain ⟨l, hl, hp⟩ := fin_choice (repF (Found.Pnp1349.zsL W) (8 * T))
    (fun ix recs => recs.length = 8 * T /\ AllW W recs /\
      forall i, i < T -> RecT mw xw p b s W V c (Found.Pnp1726.nthN L ix + 1) (lbF ix) recs i) n
    (fun ix hix => recs_true mw xw p b s W T c (Found.Pnp1726.nthN L ix + 1) V (lbF ix) hb h1 hW hS hB (hL ix hix))
  have hall : forall ix, (nthD (repF (Found.Pnp1349.zsL W) (8 * T)) l ix).length = 8 * T /\
      AllW W (nthD (repF (Found.Pnp1349.zsL W) (8 * T)) l ix) := fun ix => by
    cases Nat.lt_or_ge ix n with
    | inl h => exact ⟨(hp ix h).1, (hp ix h).2.1⟩
    | inr h =>
      rw [nthD_past _ l ix (by rw [hl]; exact h)]
      exact ⟨len_repF _ _, allW_repF W _ d0 _⟩
  exact ⟨fun ix => nthD (repF (Found.Pnp1349.zsL W) (8 * T)) l ix, fun ix => (hall ix).1, fun ix => (hall ix).2,
    fun ix hix => (hp ix hix).2.2⟩

end Found.Pnp1858

#print axioms Found.Pnp1858.len_repF
#print axioms Found.Pnp1858.allW_repF
#print axioms Found.Pnp1858.nthD_past
#print axioms Found.Pnp1858.recs_cone
