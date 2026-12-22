/-
  T330 piece 2629. found/Pnp2629 -- H67 path (i), piece K4b-1d (walk): the agreement walk of Pnp2616 with the gate-list
  evaluator of Pnp2623 in place of evB. evB z is the single bit of evG z (evB_val: on enc x w it is wire (readUn w).1
  of the gate list read from w, run on x). The walk counts the pairs (x, b) with evB (enc x w) = b and accepts exactly
  when all agree (walk_ok); it is computed on every string (cf_walkA).
    * evB, cf_evB, evB_val, beqL_one, stA_val, iter_stA, beqL_tr, bitv_le, agree_all, stA_shape, iter_shapeA, walk_val,
      walk_ok, five, cf_prS, cf_agr, cf_stA, cf_x0A, cf_iterA, cf_walkA.
  CIC dependence: none.
-/
import found.Pnp2613
import found.Pnp2623
import found.Pnp1049
import found.Owf310
import found.Owf195
namespace Found.Pnp2629
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf1 (beqL)
open Found.Owf305 (bitv)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp1013 (fET_le sET_le)
open Found.Pnp1049 (T)

/-- The single output bit of the gate-list evaluator. -/
def evB (z : List Bool) : Bool :=
  Found.Pnp679.rdW (fET (iterL Found.Pnp2623.stG (sET z).length (Found.Pnp2623.x0G z))) (Found.Pnp238.readUn (sET z)).1

theorem cf_evB : CompF T (fun z => [evB z]) := Found.Pnp2623.cf_evG

theorem evB_val (x w : List Bool) :
    evB (enc x w) = Found.Pnp679.rdW (Found.Pnp2512.runN x (Found.Pnp2623.gl w.length (Found.Pnp238.readUn w).2))
      (Found.Pnp238.readUn w).1 :=
  (List.cons.inj (Found.Pnp2623.evG_val x w)).1

def pchain : List (Prod (List Bool) Bool) -> List Bool
  | [] => []
  | p :: ps => enc (enc p.1 [p.2]) (pchain ps)

def SP (w r : List Bool) (a : Nat) : List Bool := enc w (enc r (tr a))

def prS (s : List Bool) : List Bool := fET (fET (sET s))
def rS (s : List Bool) : List Bool := sET (fET (sET s))
def acS (s : List Bool) : List Bool := sET (sET s)
def agr (s : List Bool) : List Bool := tr (bitv (beqL [evB (enc (fET (prS s)) (fET s))] (sET (prS s))))

def stA (s : List Bool) : List Bool := enc (fET s) (enc (rS s) (acS s ++ agr s))

theorem beqL_one (c b : Bool) : beqL [c] [b] = (c == b) := by cases c <;> cases b <;> rfl

theorem stA_val (w x : List Bool) (b : Bool) (r : List Bool) (a : Nat) :
    stA (SP w (enc (enc x [b]) r) a) = SP w r (a + bitv (evB (enc x w) == b)) := by
  have e1 : fET (SP w (enc (enc x [b]) r) a) = w := fET_enc _ _
  have e2 : sET (SP w (enc (enc x [b]) r) a) = enc (enc (enc x [b]) r) (tr a) := sET_enc _ _
  have eP : prS (SP w (enc (enc x [b]) r) a) = enc x [b] := by
    show fET (fET (sET _)) = _; rw [e2, fET_enc, fET_enc]
  have eR : rS (SP w (enc (enc x [b]) r) a) = r := by
    show sET (fET (sET _)) = _; rw [e2, fET_enc, sET_enc]
  have eA : acS (SP w (enc (enc x [b]) r) a) = tr a := by
    show sET (sET _) = _; rw [e2, sET_enc]
  unfold stA agr
  rw [e1, eP, eR, eA, fET_enc, sET_enc, beqL_one, Found.Owf195.tr_app]
  rfl

/-- The number of pairs the description agrees with. -/
def agreeing (w : List Bool) : List (Prod (List Bool) Bool) -> Nat
  | [] => 0
  | p :: ps => bitv (evB (enc p.1 w) == p.2) + agreeing w ps

theorem iter_stA (w : List Bool) : forall (ps : List (Prod (List Bool) Bool)) (a : Nat),
    iterL stA ps.length (SP w (pchain ps) a) = SP w [] (a + agreeing w ps)
  | [], a => rfl
  | p :: ps, a => by
    show iterL stA ps.length (stA (SP w (enc (enc p.1 [p.2]) (pchain ps)) a)) = _
    rw [stA_val, iter_stA w ps]
    show SP w [] (a + bitv (evB (enc p.1 w) == p.2) + agreeing w ps) = SP w [] (a + (bitv (evB (enc p.1 w) == p.2) + agreeing w ps))
    rw [Nat.add_assoc]

theorem beqL_tr : forall a b : Nat, beqL (tr a) (tr b) = Nat.beq a b
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => by show (true == true && beqL (tr a) (tr b)) = Nat.beq a b; rw [beqL_tr a b]; rfl

theorem bitv_le (b : Bool) : bitv b ≤ 1 := by
  cases b with
  | false => exact Nat.zero_le 1
  | true => exact Nat.le_refl 1

/-- **The count equals the number of pairs exactly when the description agrees with every pair.** -/
theorem agree_all (w : List Bool) : forall ps : List (Prod (List Bool) Bool),
    Nat.beq (agreeing w ps) ps.length = true <-> forall p, List.Mem p ps -> evB (enc p.1 w) = p.2
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | p :: ps => by
    have ih := agree_all w ps
    have le : forall qs : List (Prod (List Bool) Bool), agreeing w qs ≤ qs.length := fun qs => by
      induction qs with
      | nil => exact Nat.le_refl 0
      | cons q qs ihq =>
        show bitv (evB (enc q.1 w) == q.2) + agreeing w qs ≤ qs.length + 1
        rw [Nat.add_comm]; exact Nat.add_le_add ihq (bitv_le _)
    cases hc : (evB (enc p.1 w) == p.2) with
    | true =>
      have hp : evB (enc p.1 w) = p.2 := by
        cases h1 : evB (enc p.1 w) <;> cases h2 : p.2 <;> rw [h1, h2] at hc <;> first | rfl | cases hc
      have e : agreeing w (p :: ps) = agreeing w ps + 1 := by
        show bitv (evB (enc p.1 w) == p.2) + agreeing w ps = _; rw [hc]; exact Nat.add_comm _ _
      rw [e]
      show Nat.beq (agreeing w ps + 1) (ps.length + 1) = true <-> _
      refine ⟨fun h q hq => ?_, fun h => ?_⟩
      · cases hq with
        | head => exact hp
        | tail _ h2 => exact ih.1 h q h2
      · exact ih.2 (fun q hq => h q (List.Mem.tail _ hq))
    | false =>
      have e0 : agreeing w (p :: ps) = agreeing w ps := by
        show bitv (evB (enc p.1 w) == p.2) + agreeing w ps = _; rw [hc]; exact Nat.zero_add _
      rw [e0]
      show Nat.beq (agreeing w ps) (ps.length + 1) = true <-> _
      refine ⟨fun h => ?_, fun h => ?_⟩
      · apply False.elim
        have e := Nat.eq_of_beq_eq_true h
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (le ps) (by rw [e]; exact Nat.lt_succ_self _))
      · have hp := h p (List.Mem.head _)
        rw [hp] at hc
        have hs : (p.2 == p.2) = true := by cases p.2 <;> rfl
        rw [hs] at hc
        cases hc

theorem stA_shape (w r : List Bool) (a : Nat) :
    Exists fun r' : List Bool => Exists fun k : Nat => r'.length ≤ r.length /\ k ≤ 1 /\ stA (SP w r a) = SP w r' (a + k) := by
  have e1 : fET (SP w r a) = w := fET_enc _ _
  have e2 : sET (SP w r a) = enc r (tr a) := sET_enc _ _
  refine ⟨sET r, bitv (beqL [evB (enc (fET (fET r)) w)] (sET (fET r))), sET_le _, bitv_le _, ?_⟩
  show enc (fET (SP w r a)) (enc (sET (fET (sET (SP w r a)))) (sET (sET (SP w r a)) ++ tr (bitv (beqL [evB (enc (fET (fET (fET (sET (SP w r a))))) (fET (SP w r a)))] (sET (fET (fET (sET (SP w r a))))))))) = _
  rw [e1, e2, fET_enc, sET_enc, Found.Owf195.tr_app]
  rfl

theorem iter_shapeA (w : List Bool) : forall (i : Nat) (r : List Bool) (a : Nat),
    Exists fun r' : List Bool => Exists fun a' : Nat => r'.length ≤ r.length /\ a' ≤ a + i /\ iterL stA i (SP w r a) = SP w r' a'
  | 0, r, a => ⟨r, a, Nat.le_refl _, Nat.le_refl _, rfl⟩
  | i + 1, r, a => by
    obtain ⟨r1, k, h1, hk, e⟩ := stA_shape w r a
    obtain ⟨r2, a2, h2, ha, e2⟩ := iter_shapeA w i r1 (a + k)
    refine ⟨r2, a2, Nat.le_trans h2 h1, ?_, ?_⟩
    · refine Nat.le_trans ha ?_
      have e3 : a + (i + 1) = a + 1 + i := by lib_nat
      rw [e3]; exact Nat.add_le_add_right (Nat.add_le_add_left hk a) i
    · show iterL stA i (stA (SP w r a)) = _
      rw [e]; exact e2

def x0A (z : List Bool) : List Bool := SP (fET z) (sET (sET z)) 0

/-- The walk: |fET (sET z)| steps, then compare the count with that number. -/
def walkA (z : List Bool) : List Bool :=
  tr (bitv (beqL (acS (iterL stA (fET (sET z)).length (x0A z))) (fET (sET z))))

theorem walk_val (w : List Bool) (ps : List (Prod (List Bool) Bool)) :
    walkA (enc w (enc (tr ps.length) (pchain ps))) = tr (bitv (Nat.beq (agreeing w ps) ps.length)) := by
  have e1 : sET (enc w (enc (tr ps.length) (pchain ps))) = enc (tr ps.length) (pchain ps) := sET_enc _ _
  have e2 : fET (enc (tr ps.length) (pchain ps)) = tr ps.length := fET_enc _ _
  have e3 : x0A (enc w (enc (tr ps.length) (pchain ps))) = SP w (pchain ps) 0 := by
    show SP (fET (enc w _)) (sET (sET (enc w _))) 0 = _
    rw [fET_enc, e1, sET_enc]
  show tr (bitv (beqL (acS (iterL stA (fET (sET (enc w (enc (tr ps.length) (pchain ps))))).length
    (x0A (enc w (enc (tr ps.length) (pchain ps)))))) (fET (sET (enc w (enc (tr ps.length) (pchain ps))))))) = _
  rw [e1, e2, e3, Found.Owf147.tr_len, iter_stA, Nat.zero_add]
  show tr (bitv (beqL (sET (sET (enc w (enc [] (tr (agreeing w ps)))))) (tr ps.length))) = _
  rw [sET_enc, sET_enc, beqL_tr]

/-- **The walk accepts exactly when the description agrees with every pair.** -/
theorem walk_ok (w : List Bool) (ps : List (Prod (List Bool) Bool)) :
    walkA (enc w (enc (tr ps.length) (pchain ps))) = [true] <-> forall p, List.Mem p ps -> evB (enc p.1 w) = p.2 := by
  rw [walk_val]
  refine Iff.trans ?_ (agree_all w ps)
  cases Nat.beq (agreeing w ps) ps.length with
  | true => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | false => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

theorem five (a b c n : Nat) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) : a + a + 2 + (b + b + 2 + c) ≤ 5 * n + 4 := by
  have e : 5 * n + 4 = n + n + 2 + (n + n + 2 + n) := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ha ha) 2) (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hb hb) 2) hc)

theorem cf_prS : CompF T prS := Found.Pnp1013.cf_fs _ fET (Found.Pnp1013.cf_fs sET fET cf_sET cf_fET) cf_fET

theorem cf_agr : CompF T agr :=
  Found.Owf310.cf_eq2 T (fun s => [evB (enc (fET (prS s)) (fET s))]) (fun s => sET (prS s))
    (cf_comp T T (fun s => enc (fET (prS s)) (fET s)) (fun z => [evB z])
      (Found.Owf274.cf_cons2 T _ _ (Found.Pnp1013.cf_fs prS fET cf_prS cf_fET) cf_fET) cf_evB (fun _ _ => True.intro))
    (Found.Pnp1013.cf_fs prS sET cf_prS cf_sET)

theorem cf_stA : CompF T stA :=
  Found.Owf274.cf_cons2 T _ _ cf_fET
    (Found.Owf274.cf_cons2 T _ _ (Found.Pnp1013.cf_fs _ sET (Found.Pnp1013.cf_fs sET fET cf_sET cf_fET) cf_sET)
      (Found.Owf274.cf_app2 T _ _ (Found.Pnp1013.cf_fs sET sET cf_sET cf_sET) cf_agr))

theorem cf_x0A : CompF T x0A :=
  Found.Owf274.cf_cons2 T _ _ cf_fET
    (Found.Owf274.cf_cons2 T _ _ (Found.Pnp1013.cf_fs sET sET cf_sET cf_sET) (Found.Owf222.cf_nil T))

theorem cf_iterA : CompF T (fun z => iterL stA (fET (sET z)).length (x0A z)) :=
  Found.Owf229.cf_iterG T T stA x0A (fun z => tr (fET (sET z)).length) (fun z => (fET (sET z)).length) cf_stA cf_x0A
    (cf_comp T T (fun z => fET (sET z)) (fun y => tr y.length) (Found.Pnp1013.cf_fs sET fET cf_sET cf_fET)
      (Found.Owf222.cf_len _) (fun _ _ => True.intro))
    (fun _ _ => rfl) (.add (.mul (.c 5) .x) (.c 4)) (fun z _ i hi => by
      obtain ⟨r', a', hr, ha, e⟩ := iter_shapeA (fET z) i (sET (sET z)) 0
      refine ⟨True.intro, ?_⟩
      show (iterL stA i (SP (fET z) (sET (sET z)) 0)).length ≤ 5 * z.length + 4
      rw [e]
      show (enc (fET z) (enc r' (tr a'))).length ≤ 5 * z.length + 4
      rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len]
      refine five _ _ _ _ (fET_le z) (Nat.le_trans hr (Nat.le_trans (sET_le _) (sET_le z))) ?_
      rw [Nat.zero_add] at ha
      exact Nat.le_trans ha (Nat.le_trans (Nat.le_of_lt hi) (Nat.le_trans (fET_le _) (sET_le z))))

/-- **The agreement walk is computed on every string.** -/
theorem cf_walkA : CompF T walkA :=
  Found.Owf310.cf_eq2 T (fun z => acS (iterL stA (fET (sET z)).length (x0A z))) (fun z => fET (sET z))
    (cf_comp T T _ acS cf_iterA (Found.Pnp1013.cf_fs sET sET cf_sET cf_sET) (fun _ _ => True.intro))
    (Found.Pnp1013.cf_fs sET fET cf_sET cf_fET)

end Found.Pnp2629

#print axioms Found.Pnp2629.cf_evB
#print axioms Found.Pnp2629.evB_val
#print axioms Found.Pnp2629.beqL_one
#print axioms Found.Pnp2629.stA_val
#print axioms Found.Pnp2629.iter_stA
#print axioms Found.Pnp2629.beqL_tr
#print axioms Found.Pnp2629.bitv_le
#print axioms Found.Pnp2629.agree_all
#print axioms Found.Pnp2629.stA_shape
#print axioms Found.Pnp2629.iter_shapeA
#print axioms Found.Pnp2629.walk_val
#print axioms Found.Pnp2629.walk_ok
#print axioms Found.Pnp2629.five
#print axioms Found.Pnp2629.cf_prS
#print axioms Found.Pnp2629.cf_agr
#print axioms Found.Pnp2629.cf_stA
#print axioms Found.Pnp2629.cf_x0A
#print axioms Found.Pnp2629.cf_iterA
#print axioms Found.Pnp2629.cf_walkA
