/-
  T330 piece 2682. found/Pnp2682 -- H67 path (i), piece K6d-13m: one circuit choice for all the counter's queries.
  The rounds ask the counter only at hash lengths m < M and context lengths qd < Qb. Under the hypothesis that HitL
  has polynomial-size circuits (Pnp2677.circ_counter, a hypothesis, never an axiom), finitely many existence
  statements give one circuit choice Cf (Pnp2658.seeds_fn, used twice): at every m < M and qd < Qb the circuit
  Cf m qd has size at most pe e (hInLen l L n m qd (lL+1) (m(lL+1)) m) and answers the counter's question on the
  honest inputs of that shape (CSpecB, cf_exists). With it the threshold counts read from the circuits equal the
  counts from hitZ (wcnt_circB, the bounded form of Pnp2679.wcnt_circ).
    * GoodC, CSpecB, cf_exists, wcnt_circB.
  CIC dependence: none.
-/
import found.Pnp2681
import found.Pnp2679
namespace Found.Pnp2682
set_option autoImplicit false
open Found.Pnp679 (Circ sizeC evalC rdW InPpoly)
open Found.Pnp2591 (wcnt)
open Found.Pnp2644 (hitZ)
open Found.Pnp2676 (hIn HitL)
open Found.Pnp2677 (hInLen)
open Found.Pnp2679 (Qof wcntC len_take_add len_drop_add bool_eq_of_iff)

/-- The circuit C (output wire o) is good for hash length m and context length qd. -/
def GoodC (e : Found.Pnp3.PE) (n L l : Nat) (f : List Bool -> Bool) (m qd : Nat) (C : Prod Circ Nat) : Prop :=
  sizeC C.1 <= Found.Pnp3.pe e (hInLen l L n m qd (l * L + 1) (m * (l * L + 1)) m) /\
  forall (q : Prod (List (List Bool)) (List Bool)) (s t : List Bool), (Qof f q).length = qd ->
    s.length = m * (l * L + 1) -> t.length = m ->
    (rdW (evalC (Found.Pnp191.asg (hIn l L n m (Qof f q) (false :: Found.Pnp2654.zs (l * L)) s t)) C.1) C.2 = true <->
      hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) (s ++ t) = true)

def CSpecB (e : Found.Pnp3.PE) (n L l : Nat) (f : List Bool -> Bool) (M Qb : Nat) (Cf : Nat -> Nat -> Prod Circ Nat) : Prop :=
  forall m qd, m < M -> qd < Qb -> GoodC e n L l f m qd (Cf m qd)

/-- **One circuit choice for all queries.** -/
theorem cf_exists (hP : InPpoly HitL) : Exists fun e : Found.Pnp3.PE =>
    forall (n L l : Nat) (f : List Bool -> Bool) (M Qb : Nat), Exists fun Cf => CSpecB e n L l f M Qb Cf :=
  match Found.Pnp2677.circ_counter hP with
  | ⟨e, he⟩ => ⟨e, fun n L l f M Qb => by
    have one : forall m qd, Exists fun C : Prod Circ Nat => GoodC e n L l f m qd C := fun m qd =>
      match he n L l m f qd (m * (l * L + 1)) m with
      | ⟨C, o, hs, hv⟩ => ⟨(C, o), hs, fun q s t hq h1 h2 => hv q s t hq h1 h2 h1⟩
    have row : forall m, Exists fun F : Nat -> Prod Circ Nat => forall qd, qd < Qb -> GoodC e n L l f m qd (F qd) :=
      fun m => Found.Pnp2658.seeds_fn (fun qd C => GoodC e n L l f m qd C) (one m) ([], 0) Qb
    obtain ⟨Cf, hCf⟩ := Found.Pnp2658.seeds_fn (fun m F => forall qd, qd < Qb -> GoodC e n L l f m qd (F qd)) row
      (fun _ => ([], 0)) M
    exact ⟨Cf, fun m qd hm hq => hCf m hm qd hq⟩⟩

/-- **The counter's counts from the circuit choice.** -/
theorem wcnt_circB (e : Found.Pnp3.PE) (n L l M Qb m : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat)
    (hC : CSpecB e n L l f M Qb Cf) (hm : m < M) (q : Prod (List (List Bool)) (List Bool)) (hq : (Qof f q).length < Qb) :
    forall T : List (List Bool), (forall z, List.Mem z T -> z.length = m * (l * L + 1) + m) ->
      wcntC n L l m Cf (Qof f q) T = wcnt (hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q)) T
  | [], _ => rfl
  | z :: T, hT => by
    show cond _ 1 0 + wcntC n L l m Cf (Qof f q) T = cond _ 1 0 + _
    rw [wcnt_circB e n L l M Qb m f Cf hC hm q hq T (fun z' h => hT z' (.tail _ h))]
    have hz := hT z (.head _)
    have hs := len_take_add (m * (l * L + 1)) m z hz
    have ht := len_drop_add (m * (l * L + 1)) m z hz
    have e1 := bool_eq_of_iff _ _ ((hC m (Qof f q).length hm hq).2 q _ _ rfl hs ht)
    rw [Found.Pnp2671.take_drop'] at e1
    exact congrArg (fun b : Bool => cond b 1 0 + wcnt (hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q)) T) e1

end Found.Pnp2682

#print axioms Found.Pnp2682.cf_exists
#print axioms Found.Pnp2682.wcnt_circB
