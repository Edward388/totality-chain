/-
  T330 piece 2236. found/Pnp2236 -- the weighted clause polynomial of a tableau window has bounded degree
  in every coordinate, so the sum-check round condition holds (gap reduction, window 5 side).

  litS K s v = s (1 - v) + (1 - s) v is the falseness term of a literal whose sign is the value s (a
  polynomial in the index, e.g. a pattern bit); at a Boolean sign it is litR (litS_emb). clS L T c x
  multiplies the falseness terms of the literals of c, the literal (S, G) reading the table extension at
  the positions G x. If every sign and every position coordinate has degree at most 1 in every
  coordinate, the clause polynomial has degree at most |c| (1 + L) (per_clS); the weights eqL beta have
  degree at most 1 (eqL_per); so the weighted clause polynomial has degree at most 1 + |c| (1 + L) in every
  coordinate and the sum-check round condition holds (has_win).
    * per_neg, per_omf, litS, litS_emb, per_litS, clS, per_clS, eqL_per, has_win.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2235

namespace Found.Pnp2236

set_option autoImplicit false

open DetChain
open Found.Pnp2225 (embB litR)
open Found.Pnp2226 (mleR)
open Found.Pnp2227 (eqT eqL)
open Found.Pnp2231 (HasRound)
open Found.Pnp2233 (PolyIn polyIn_const polyIn_var polyIn_add polyIn_mul PerVar per_has)
open Found.Pnp2234 (AllP polyIn_neg polyIn_omf per_congr per_const per_add per_mul per_mono)
open Found.Pnp2235 (per_comp)

variable {R : Type} (K : CRing R)

theorem per_neg (d : Nat) : forall (m : Nat) (W : List R -> R), PerVar K d m W -> PerVar K d m (fun xs => K.neg (W xs))
  | 0, _, _ => True.intro
  | m + 1, _, h => And.intro (fun xs => polyIn_neg K d _ (h.1 xs)) (fun r => per_neg d m _ (h.2 r))

theorem per_omf (d m : Nat) (W : List R -> R) (h : PerVar K d m W) : PerVar K d m (fun xs => K.add K.one (K.neg (W xs))) :=
  per_add K d m _ _ (per_const K d K.one m) (per_neg K d m W h)

/-- The falseness term of a literal with sign value s at the value v. -/
def litS (s v : R) : R := K.add (K.mul s (K.add K.one (K.neg v))) (K.mul (K.add K.one (K.neg s)) v)

theorem litS_emb (v : R) : forall b : Bool, litS K (embB K b) v = litR K b v
  | true => by
    show K.add (K.mul K.one (K.add K.one (K.neg v))) (K.mul (K.add K.one (K.neg K.one)) v) = K.add K.one (K.neg v)
    lib_ring
  | false => by
    show K.add (K.mul K.zero (K.add K.one (K.neg v))) (K.mul (K.add K.one (K.neg K.zero)) v) = v
    lib_ring

theorem per_litS (L m : Nat) (S V : List R -> R) (hs : PerVar K 1 m S) (hv : PerVar K L m V) :
    PerVar K (1 + L) m (fun xs => litS K (S xs) (V xs)) :=
  per_add K (1 + L) m _ _ (per_mul K 1 L m _ _ hs (per_omf K L m V hv)) (per_mul K 1 L m _ _ (per_omf K 1 m S hs) hv)

/-- The clause polynomial: literals (sign function, position functions) read the table extension. -/
def clS (L : Nat) (T : List Bool -> R) : List ((List R -> R) × List (List R -> R)) -> List R -> R
  | [], _ => K.one
  | l :: c, x => K.mul (litS K (l.1 x) (mleR K L T (l.2.map (fun g => g x)))) (clS L T c x)

theorem per_clS (L : Nat) (T : List Bool -> R) (m : Nat) : forall c : List ((List R -> R) × List (List R -> R)),
    AllP (fun l => PerVar K 1 m l.1 /\ AllP (PerVar K 1 m) l.2) c -> PerVar K (c.length * (1 + L)) m (clS K L T c)
  | [], _ => per_const K _ K.one m
  | l :: c, h => by
    have a := per_mul K (1 + L) (c.length * (1 + L)) m _ _
      (per_litS K L m l.1 _ h.1.1 (per_comp K L T m l.2 h.1.2)) (per_clS L T m c h.2)
    have e : 1 + L + c.length * (1 + L) = (c.length + 1) * (1 + L) := by rw [Nat.succ_mul, Nat.add_comm]
    rw [e] at a
    exact a

theorem eqL_per : forall (m : Nat) (beta : List R), PerVar K 1 m (eqL K beta)
  | 0, _ => True.intro
  | m + 1, [] => And.intro (fun _ => polyIn_const K 1 K.one) (fun _ => per_const K 1 K.one m)
  | m + 1, b :: beta => And.intro
      (fun xs => by
        have t1 : PolyIn K 1 (fun X => K.mul b X) := polyIn_mul K 0 1 _ _ (polyIn_const K 0 b) (polyIn_var K 0)
        have t2 : PolyIn K 1 (fun X => K.mul (K.add K.one (K.neg b)) (K.add K.one (K.neg X))) :=
          polyIn_mul K 0 1 _ _ (polyIn_const K 0 _) (polyIn_omf K 1 _ (polyIn_var K 0))
        exact polyIn_mul K 1 0 _ _ (polyIn_add K 1 _ _ t1 t2) (polyIn_const K 0 (eqL K beta xs)))
      (fun r => per_mul K 0 1 m _ _ (per_const K 0 (eqT K b r) m) (eqL_per m beta))

/-- The weighted clause polynomial satisfies the sum-check round condition. -/
theorem has_win (L : Nat) (T : List Bool -> R) (m : Nat) (beta : List R) (c : List ((List R -> R) × List (List R -> R)))
    (h : AllP (fun l => PerVar K 1 m l.1 /\ AllP (PerVar K 1 m) l.2) c) :
    HasRound K (1 + c.length * (1 + L)) m (fun x => K.mul (eqL K beta x) (clS K L T c x)) :=
  per_has K _ m _ (per_mul K 1 (c.length * (1 + L)) m _ _ (eqL_per K m beta) (per_clS K L T m c h))

end Found.Pnp2236

#print axioms Found.Pnp2236.per_neg
#print axioms Found.Pnp2236.per_omf
#print axioms Found.Pnp2236.litS
#print axioms Found.Pnp2236.litS_emb
#print axioms Found.Pnp2236.per_litS
#print axioms Found.Pnp2236.clS
#print axioms Found.Pnp2236.per_clS
#print axioms Found.Pnp2236.eqL_per
#print axioms Found.Pnp2236.has_win
