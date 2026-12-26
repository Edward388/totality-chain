/-
  T330 piece 2814. found/Pnp2814 -- H67 path (i), piece K6f-23b: counter circuits that do not depend on the table.
  circ_counter (Pnp2677) picks its circuit after the table f, but the circuit it picks does not depend on f. Here the
  quantifiers are put in the order the final circuit family needs: one circuit per (n, L, l, m, qd) that answers the
  counter question for every table f and pair q whose encoded question has length qd (circ_counterU). Finitely many
  such choices are collected into one function Cf : m -> qd -> circuit with a common polynomial size bound, without
  any choice principle, by seeds_fn (Pnp2658) twice (cf_fun), and Cf meets the counter spec LSpec (Pnp2727) for every
  table, every point list and every m < M whose question length is below QB (cf_lspec).
    * circ_counterU, cf_fun, cf_lspec.
  CIC dependence: none.
-/
import found.Pnp2813
namespace Found.Pnp2814
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp679 (Circ sizeC evalC rdW InPpoly)
open Found.Pnp2676 (hIn HitL)
open Found.Pnp2677 (hInLen)

/-- **One counter circuit per question length, for every table.** -/
theorem circ_counterU (hP : InPpoly HitL) : Exists fun e : Found.Pnp3.PE =>
    forall (n L l m qd sl tl : Nat), Exists fun C : Circ => Exists fun o : Nat =>
      sizeC C <= Found.Pnp3.pe e (hInLen l L n m qd (l * L + 1) sl tl) /\
      forall (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (s t : List Bool),
        (Found.Pnp2679.Qof f q).length = qd -> s.length = sl -> t.length = tl -> s.length = m * (l * L + 1) ->
        (rdW (evalC (Found.Pnp191.asg (hIn l L n m (Found.Pnp2679.Qof f q) (false :: Found.Pnp2654.zs (l * L)) s t)) C) o = true <->
          Found.Pnp2644.hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) (s ++ t) = true) :=
  match hP with
  | ⟨e, he⟩ => ⟨e, fun n L l m qd sl tl =>
    match he (hInLen l L n m qd (l * L + 1) sl tl) with
    | ⟨C, o, hs, hv⟩ => ⟨C, o, hs, fun f q s t hq h1 h2 hs' => by
        have hlen : (hIn l L n m (Found.Pnp2679.Qof f q) (false :: Found.Pnp2654.zs (l * L)) s t).length =
            hInLen l L n m qd (l * L + 1) sl tl := by
          rw [Found.Pnp2677.len_hIn_eq, hq, h1, h2]
          show hInLen l L n m qd ((Found.Pnp2654.zs (l * L)).length + 1) sl tl = _
          rw [Found.Pnp2676.zs_len']
        rw [hv _ hlen]
        exact Found.Pnp2676.hit_HitL n L l m f q s t hs'⟩⟩

/-- The counter spec of one circuit at (m, qd). -/
def CSp (e : Found.Pnp3.PE) (n L l m qd : Nat) (Co : Prod Circ Nat) : Prop :=
  sizeC Co.1 <= Found.Pnp3.pe e (hInLen l L n m qd (l * L + 1) (m * (l * L + 1)) m) /\
  forall (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (s t : List Bool),
    (Found.Pnp2679.Qof f q).length = qd -> s.length = m * (l * L + 1) -> t.length = m ->
    (rdW (evalC (Found.Pnp191.asg (hIn l L n m (Found.Pnp2679.Qof f q) (false :: Found.Pnp2654.zs (l * L)) s t)) Co.1) Co.2 = true <->
      Found.Pnp2644.hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) (s ++ t) = true)

/-- **The counter circuits as one function of (m, qd), without choice.** -/
theorem cf_fun (hP : InPpoly HitL) : Exists fun e : Found.Pnp3.PE => forall (n L l M QB : Nat),
    Exists fun Cf : Nat -> Nat -> Prod Circ Nat => forall m, m < M -> forall qd, qd < QB -> CSp e n L l m qd (Cf m qd) := by
  obtain ⟨e, he⟩ := circ_counterU hP
  refine ⟨e, fun n L l M QB => ?_⟩
  have row : forall m, Exists fun F : Nat -> Prod Circ Nat => forall qd, qd < QB -> CSp e n L l m qd (F qd) := fun m =>
    Found.Pnp2658.seeds_fn (fun qd Co => CSp e n L l m qd Co) (fun qd => by
      obtain ⟨C, o, hs, hv⟩ := he n L l m qd (m * (l * L + 1)) m
      exact ⟨(C, o), hs, fun f q s t hq h1 h2 => hv f q s t hq h1 h2 h1⟩) ([], 0) QB
  exact Found.Pnp2658.seeds_fn (fun m F => forall qd, qd < QB -> CSp e n L l m qd (F qd)) row (fun _ => ([], 0)) M

/-- **The collected circuits meet the counter spec for every table.** -/
theorem cf_lspec (e : Found.Pnp3.PE) (n L l M QB : Nat) (Cf : Nat -> Nat -> Prod Circ Nat)
    (hCf : forall m, m < M -> forall qd, qd < QB -> CSp e n L l m qd (Cf m qd))
    (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (hq : (Found.Pnp2679.Qof f q).length < QB)
    (m : Nat) (hm : m < M) : Found.Pnp2727.LSpec n L l f Cf m q :=
  fun s t hs ht => (hCf m hm _ hq).2 f q s t rfl hs ht

end Found.Pnp2814

#print axioms Found.Pnp2814.circ_counterU
#print axioms Found.Pnp2814.cf_fun
#print axioms Found.Pnp2814.cf_lspec
