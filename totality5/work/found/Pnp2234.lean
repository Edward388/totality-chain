/-
  T330 piece 2234. found/Pnp2234 -- degree bookkeeping for multilinear extensions and their
  compositions (gap reduction, window 5 side: the clause polynomial of the tableau has bounded degree in
  every coordinate).

  polyIn_neg, polyIn_omf: negation and one minus keep the degree. polyIn_eqF: eqF (f X) b has the degree
  of f. mle_comp: the multilinear extension in L variables evaluated at L functions of degree at most 1
  is a polynomial of degree at most L (first coordinate split and polyIn_mul). per_congr: PerVar respects
  pointwise equality; per_add, per_mul: sums keep, products add the per-variable degree; per_const.
  mle_per: the multilinear extension itself has degree at most 1 in every coordinate (with mle_lin for
  the shifted tables).
    * polyIn_neg, polyIn_omf, polyIn_eqF, AllP, mle_comp, per_congr, per_const, per_add, per_mul, per_mono,
      mle_per.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2233

namespace Found.Pnp2234

set_option autoImplicit false

open DetChain
open LibPoly (ev)
open Found.Pnp2226 (mleR eqF)
open Found.Pnp2228 (mle_lin)
open Found.Pnp2233 (PolyIn polyIn_const polyIn_var polyIn_add polyIn_mul polyIn_mono polyIn_congr PerVar)

variable {R : Type} (K : CRing R)

theorem polyIn_neg (d : Nat) (f : R -> R) (hf : PolyIn K d f) : PolyIn K d (fun X => K.neg (f X)) :=
  polyIn_congr K (0 + d) _ _ (fun X => by show K.mul (K.neg K.one) (f X) = K.neg (f X); lib_ring)
    (polyIn_mul K 0 d _ _ (polyIn_const K 0 (K.neg K.one)) hf) |> fun h =>
      match h with
      | Exists.intro p hp => Exists.intro p (And.intro (by rw [Nat.zero_add] at hp; exact hp.1) hp.2)

theorem polyIn_omf (d : Nat) (f : R -> R) (hf : PolyIn K d f) : PolyIn K d (fun X => K.add K.one (K.neg (f X))) :=
  polyIn_add K d _ _ (polyIn_const K d K.one) (polyIn_neg K d f hf)

theorem polyIn_eqF (d : Nat) (f : R -> R) (hf : PolyIn K d f) : forall b : Bool, PolyIn K d (fun X => eqF K (f X) b)
  | true => hf
  | false => polyIn_omf K d f hf

/-- Every element satisfies P. -/
def AllP {β : Type} (P : β -> Prop) : List β -> Prop
  | [] => True
  | x :: l => P x /\ AllP P l

theorem mle_comp : forall (L : Nat) (T : List Bool -> R) (gs : List (R -> R)), AllP (PolyIn K 1) gs ->
    PolyIn K L (fun X => mleR K L T (gs.map (fun g => g X)))
  | 0, T, _, _ => polyIn_const K 0 (T [])
  | L + 1, _, [], _ => polyIn_const K (L + 1) K.zero
  | L + 1, T, g :: gs, h => by
    have a0 := polyIn_mul K 1 L _ _ (polyIn_eqF K 1 g h.1 false) (mle_comp L (fun y => T (false :: y)) gs h.2)
    have a1 := polyIn_mul K 1 L _ _ (polyIn_eqF K 1 g h.1 true) (mle_comp L (fun y => T (true :: y)) gs h.2)
    have s := polyIn_add K (1 + L) _ _ a0 a1
    rw [Nat.add_comm 1 L] at s
    exact s

theorem per_congr (d : Nat) : forall (m : Nat) (W W' : List R -> R), (forall xs, W xs = W' xs) ->
    PerVar K d m W -> PerVar K d m W'
  | 0, _, _, _, _ => True.intro
  | m + 1, _, _, h, hw => And.intro
      (fun xs => polyIn_congr K d _ _ (fun X => h (X :: xs)) (hw.1 xs))
      (fun r => per_congr d m _ _ (fun xs => h (r :: xs)) (hw.2 r))

theorem per_const (d : Nat) (c : R) : forall m : Nat, PerVar K d m (fun _ => c)
  | 0 => True.intro
  | m + 1 => And.intro (fun _ => polyIn_const K d c) (fun _ => per_const d c m)

theorem per_add (d : Nat) : forall (m : Nat) (W V : List R -> R), PerVar K d m W -> PerVar K d m V ->
    PerVar K d m (fun xs => K.add (W xs) (V xs))
  | 0, _, _, _, _ => True.intro
  | m + 1, _, _, hw, hv => And.intro
      (fun xs => polyIn_add K d _ _ (hw.1 xs) (hv.1 xs))
      (fun r => per_add d m _ _ (hw.2 r) (hv.2 r))

theorem per_mul (a b : Nat) : forall (m : Nat) (W V : List R -> R), PerVar K a m W -> PerVar K b m V ->
    PerVar K (a + b) m (fun xs => K.mul (W xs) (V xs))
  | 0, _, _, _, _ => True.intro
  | m + 1, _, _, hw, hv => And.intro
      (fun xs => polyIn_mul K a b _ _ (hw.1 xs) (hv.1 xs))
      (fun r => per_mul a b m _ _ (hw.2 r) (hv.2 r))

theorem per_mono (d d' : Nat) (hd : d <= d') : forall (m : Nat) (W : List R -> R), PerVar K d m W -> PerVar K d' m W
  | 0, _, _ => True.intro
  | m + 1, _, hw => And.intro
      (fun xs => polyIn_mono K d d' hd _ (hw.1 xs))
      (fun r => per_mono d d' hd m _ (hw.2 r))

theorem mle_per : forall (m : Nat) (f : List Bool -> R), PerVar K 1 m (mleR K m f)
  | 0, _ => True.intro
  | m + 1, f => And.intro
      (fun xs => by
        have a0 := polyIn_mul K 1 0 _ _ (polyIn_eqF K 1 (fun X => X) (polyIn_var K 0) false)
          (polyIn_const K 0 (mleR K m (fun y => f (false :: y)) xs))
        have a1 := polyIn_mul K 1 0 _ _ (polyIn_eqF K 1 (fun X => X) (polyIn_var K 0) true)
          (polyIn_const K 0 (mleR K m (fun y => f (true :: y)) xs))
        exact polyIn_add K 1 _ _ a0 a1)
      (fun r => per_congr K 1 m _ _
        (fun xs => mle_lin K (eqF K r false) (eqF K r true) m (fun y => f (false :: y)) (fun y => f (true :: y)) xs)
        (mle_per m _))

end Found.Pnp2234

#print axioms Found.Pnp2234.polyIn_neg
#print axioms Found.Pnp2234.polyIn_omf
#print axioms Found.Pnp2234.polyIn_eqF
#print axioms Found.Pnp2234.AllP
#print axioms Found.Pnp2234.mle_comp
#print axioms Found.Pnp2234.per_congr
#print axioms Found.Pnp2234.per_const
#print axioms Found.Pnp2234.per_add
#print axioms Found.Pnp2234.per_mul
#print axioms Found.Pnp2234.per_mono
#print axioms Found.Pnp2234.mle_per
