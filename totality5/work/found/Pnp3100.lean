/-
  T330 piece 3100. found/Pnp3100 -- H67 route (i), MagU piece MU3c-24d: the round picks a candidate string.
  The least-value choice commutes with mapping (aminA_map, amin_map), and the counted candidate list of the loop is
  the candidate strings mapped to (count of yes answers, point) (mapC_usOf). So on a nonempty candidate list the
  round value map picks the candidate string y* with the least count of yes answers, and returns (that count, pt y*)
  (outR_pick). This is the form in which one loop round meets one round of the decider.
    * aminA_map, amin_map, mapC_usOf, cntOf, outR_pick.
  CIC dependence: none.
-/
import found.Pnp3099
namespace Found.Pnp3100
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2636 (amin aminA)
open Found.Pnp3028 (CT)
open Found.Pnp3030 (cntL mapC)
open Found.Pnp3061 (ansOf)
open Found.Pnp3065 (usOf)
open Found.Pnp3081 (outR)
open Found.Pnp3098 (outR_val)

variable {T : Ty}

theorem cond_map {A B : Type} (h : A -> B) (b y : A) : forall c : Bool, h (cond c b y) = cond c (h b) (h y)
  | true => rfl
  | false => rfl

theorem aminA_map {A B : Type} (K : B -> Nat) (h : A -> B) : forall (l : List A) (b : A),
    aminA K (h b) (l.map h) = h (aminA (fun a => K (h a)) b l)
  | [], _ => rfl
  | y :: l, b => by
    show aminA K (cond (Nat.ble (K (h b)) (K (h y))) (h b) (h y)) (l.map h) =
      h (aminA (fun a => K (h a)) (cond (Nat.ble (K (h b)) (K (h y))) b y) l)
    rw [← cond_map h b y]
    exact aminA_map K h l _

theorem amin_map {A B : Type} (K : B -> Nat) (h : A -> B) (d : B) (d' : A) : forall l : List A, l ≠ [] ->
    amin K d (l.map h) = h (amin (fun a => K (h a)) d' l)
  | [], hn => absurd rfl hn
  | y :: l, _ => aminA_map K h l y

theorem mapC_usOf (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (c0 : List Bool) (xs : List (List Bool)) :
    forall ys : List (List Bool),
    mapC (usOf qf pt c0 xs ys) = ys.map (fun y => (cntL (ansOf qf c0 xs y), pt y))
  | [] => rfl
  | _ :: ys => congrArg (List.cons _) (mapC_usOf qf pt c0 xs ys)

/-- the count of yes answers of a candidate string. -/
def cntOf (qf : List Bool -> List Bool) (c0 : List Bool) (xs : List (List Bool)) (y : List Bool) : Nat :=
  cntL (ansOf qf c0 xs y)

/-- **the round picks the candidate string with the least count.** -/
theorem outR_pick (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool)) (cR : List Bool)
    (y : Ty.D (CT T)) (d : List Bool) (hne : ys ≠ []) :
    outR qf pt xs ys cR y =
      ((cntOf qf (enc (cV (vc (CT T) y)) cR) xs (amin (cntOf qf (enc (cV (vc (CT T) y)) cR) xs) d ys),
        pt (amin (cntOf qf (enc (cV (vc (CT T) y)) cR) xs) d ys)) : Nat × Ty.D T) := by
  rw [outR_val, mapC_usOf]
  exact amin_map (fun p : Nat × Ty.D T => p.1) (fun y' => (cntOf qf (enc (cV (vc (CT T) y)) cR) xs y', pt y')) y d ys hne

end Found.Pnp3100

#print axioms Found.Pnp3100.cond_map
#print axioms Found.Pnp3100.aminA_map
#print axioms Found.Pnp3100.amin_map
#print axioms Found.Pnp3100.mapC_usOf
#print axioms Found.Pnp3100.outR_pick
