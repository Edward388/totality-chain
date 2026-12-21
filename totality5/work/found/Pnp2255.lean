/-
  T330 piece 2255. found/Pnp2255 -- the honest oracle and the Boolean-value test as a clause polynomial
  (gap reduction, window 5 side).

  The honest oracle is the multilinear extension mleR T itself. On a line it has degree at most L in the
  line variable (polyIn_mle_line, Pnp2235 per_comp with one variable), so the self-corrected reading returns
  it exactly (scr_mle), and the oracle verifier of Pnp2254 is the verifier with reader mleR T, at every h
  (or_complete). The Boolean-value test is a clause polynomial with two literals reading the coordinates:
  clQ Q (btCs L) x = Bt Q x for |x| = L (bt_clQ), so Pnp2254 applies to it as well (bt_acc).
    * polyIn_mle_line, scr_mle, or_complete, mm, projT, projT_map, len_projT, btCs, bt_clQ, btCs_len, bt_acc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2254

namespace Found.Pnp2255

set_option autoImplicit false

open DetChain
open LibPoly (ev Dist)
open Found.Pnp2225 (embB)
open Found.Pnp2226 (mleR)
open Found.Pnp2231 (accS)
open Found.Pnp2233 (PolyIn polyIn_mono polyIn_congr)
open Found.Pnp2235 (per_comp)
open Found.Pnp2237 (interp)
open Found.Pnp2238 (interp_eq)
open Found.Pnp2240 (Wb)
open Found.Pnp2245 (clQ)
open Found.Pnp2246 (Bt)
open Found.Pnp2252 (affL)
open Found.Pnp2253 (lineF lineF_map len_lineF allP_lineF affL_zero scr map_congr')
open Found.Pnp2254 (accS_pt)

variable {R : Type} (K : CRing R)

theorem polyIn_mle_line (L : Nat) (T : List Bool -> R) (q h : List R) :
    PolyIn K L (fun X => mleR K L T (affL K X q h)) :=
  polyIn_congr K _ _ _ (fun X => by show mleR K L T ((lineF K q h).map (fun g => g [X])) = _; rw [lineF_map])
    ((per_comp K L T 1 (lineF K q h) (allP_lineF K q h)).1 [])

theorem scr_mle (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one) (d L : Nat) (T : List Bool -> R)
    (q h ts : List R) (hh : h.length = L) (hq : q.length = L) (hd : Dist ts) (hl : ts.length = L * (d + 1) + 1) :
    scr K inv (mleR K L T) q h ts = mleR K L T q := by
  unfold scr
  have le : L <= L * (d + 1) := by
    have t := Nat.mul_le_mul_left L (Nat.succ_le_succ (Nat.zero_le d))
    rw [Nat.mul_one] at t
    exact t
  rw [interp_eq K hK h10 inv hinv _ ts hd hl _ (polyIn_mono K L _ le _ (polyIn_mle_line K L T q h)), affL_zero K q h (by rw [hq, hh])]

/-- With the honest oracle the oracle verifier is the verifier with reader mleR T. -/
theorem or_complete (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one) (deq : R -> Bool)
    (d L dv m : Nat) (T : List Bool -> R) (ts : List R) (hd : Dist ts) (hl : ts.length = L * (d + 1) + 1)
    (cs : List ((List R -> R) × List (List R -> R))) (hcs : forall l, l ∈ cs -> l.2.length = L)
    (beta : List R) (Pv : List R -> List R) (rs h : List R) (hr : rs.length = m) (hh : h.length = L) :
    accS K deq dv m (Wb K (clQ K (fun z => scr K inv (mleR K L T) z h ts) cs) beta) Pv K.zero rs =
      accS K deq dv m (Wb K (clQ K (mleR K L T) cs) beta) Pv K.zero rs := by
  apply accS_pt K deq dv m _ _ Pv K.zero rs hr
  show K.mul _ (clQ K (fun z => scr K inv (mleR K L T) z h ts) cs rs) = K.mul _ (clQ K (mleR K L T) cs rs)
  rw [cl_eq cs hcs]
  where
    cl_eq : forall cs : List ((List R -> R) × List (List R -> R)), (forall l, l ∈ cs -> l.2.length = L) ->
        clQ K (fun z => scr K inv (mleR K L T) z h ts) cs rs = clQ K (mleR K L T) cs rs
      | [], _ => rfl
      | l :: cs, hc => by
        show K.mul (Found.Pnp2236.litS K (l.1 rs) (scr K inv (mleR K L T) (l.2.map (fun g => g rs)) h ts)) _ =
          K.mul (Found.Pnp2236.litS K (l.1 rs) (mleR K L T (l.2.map (fun g => g rs)))) _
        rw [scr_mle K hK h10 inv hinv d L T _ h ts hh (by rw [Found.Pnp2244.len_map']; exact hc l (List.Mem.head cs)) hd hl,
          cl_eq cs (fun l' hl' => hc l' (List.Mem.tail l hl'))]

theorem mm (a : R) (x : List R) : forall l : List (List R -> R),
    (l.map (fun g => fun x => g x.tail)).map (fun g => g (a :: x)) = l.map (fun g => g x)
  | [] => rfl
  | g :: l => congrArg (List.cons (g x)) (mm a x l)

/-- The coordinate functions. -/
def projT : Nat -> List (List R -> R)
  | 0 => []
  | n + 1 => (fun x => x.headD K.zero) :: (projT n).map (fun g => fun x => g x.tail)

theorem projT_map : forall (n : Nat) (x : List R), x.length = n -> (projT K n).map (fun g => g x) = x
  | 0, [], _ => rfl
  | 0, _ :: _, e => Nat.noConfusion e
  | _ + 1, [], e => Nat.noConfusion e
  | n + 1, a :: x, e => by
    show a :: ((projT K n).map (fun g => fun x => g x.tail)).map (fun g => g (a :: x)) = a :: x
    rw [mm a x (projT K n), projT_map n x (Nat.succ.inj e)]

theorem len_projT : forall n : Nat, (projT K n).length = n
  | 0 => rfl
  | n + 1 => by
    show ((projT K n).map _).length + 1 = n + 1
    rw [Found.Pnp2244.len_map', len_projT n]

/-- The Boolean-value test as two literals reading the coordinates. -/
def btCs (L : Nat) : List ((List R -> R) × List (List R -> R)) := [(fun _ => K.one, projT K L), (fun _ => K.zero, projT K L)]

theorem bt_clQ (L : Nat) (Q : List R -> R) (x : List R) (hx : x.length = L) : clQ K Q (btCs K L) x = Bt K Q x := by
  show K.mul (Found.Pnp2236.litS K K.one (Q ((projT K L).map (fun g => g x))))
      (K.mul (Found.Pnp2236.litS K K.zero (Q ((projT K L).map (fun g => g x)))) K.one) = K.mul (Q x) (K.add K.one (K.neg (Q x)))
  rw [projT_map K L x hx]
  unfold Found.Pnp2236.litS
  lib_ring

theorem btCs_len (L : Nat) : forall l, l ∈ btCs K L -> l.2.length = L := by
  intro l hl
  cases hl with
  | head => exact len_projT K L
  | tail _ t =>
    cases t with
    | head => exact len_projT K L
    | tail _ t2 => exact nomatch t2

/-- The verifier on the clause form of the test is the verifier on Bt. -/
theorem bt_acc (deq : R -> Bool) (dv L : Nat) (Q : List R -> R) (beta : List R) (Pv : List R -> List R) (rs : List R)
    (hr : rs.length = L) :
    accS K deq dv L (Wb K (clQ K Q (btCs K L)) beta) Pv K.zero rs = accS K deq dv L (Wb K (Bt K Q) beta) Pv K.zero rs := by
  apply accS_pt K deq dv L _ _ Pv K.zero rs hr
  show K.mul _ (clQ K Q (btCs K L) rs) = K.mul _ (Bt K Q rs)
  rw [bt_clQ K L Q rs hr]

end Found.Pnp2255

#print axioms Found.Pnp2255.polyIn_mle_line
#print axioms Found.Pnp2255.scr_mle
#print axioms Found.Pnp2255.or_complete
#print axioms Found.Pnp2255.mm
#print axioms Found.Pnp2255.projT
#print axioms Found.Pnp2255.projT_map
#print axioms Found.Pnp2255.len_projT
#print axioms Found.Pnp2255.btCs
#print axioms Found.Pnp2255.bt_clQ
#print axioms Found.Pnp2255.btCs_len
#print axioms Found.Pnp2255.bt_acc
