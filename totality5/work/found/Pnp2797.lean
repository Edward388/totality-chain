/-
  T330 piece 2797. found/Pnp2797 -- H67 path (i), piece K6f-21j2: the whole circuit on top of the point records.
  Given a circuit R1 with point records R2 that satisfy the record invariants and read the points ps, fullR puts on
  top of it the fill circuit fillH (Pnp2777, comparison bits from the input table at base), appends the fill point
  and its value bit as one more record (addR, recR of Pnp2789; rb_fill of Pnp2795) and asks the final query decC
  (Pnp2791). Its output wire is PrefL (pIn n L (Qps f (ps ++ [firstD f V0 d pts])) [] L) with V0 the search output
  toV L (srch (Pq n L f ps) L []) (full_valR): exactly the query of gap_no / gap_yes (Pnp2793).
    * rec_ext, fullR, len_addR, tail_val, full_valR.
  CIC dependence: none.
-/
import found.Pnp2796
import found.Pnp2795
namespace Found.Pnp2797
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV evalC)
open Found.Pnp191 (asg)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB QF)
open Found.Pnp2700 (rbL)
open Found.Pnp2665 (toV)
open Found.Pnp2761 (PrefL pIn)
open Found.Pnp2764 (pInF)
open Found.Pnp2789 (addR recR)

/-- Record invariants pass to an extended circuit. -/
theorem rec_ext (x : Nat -> Bool) (f : List Bool -> Bool) (C X : Circ) (W : List (Prod (List Nat) Nat))
    (hWK : forall p, List.Mem p W -> (forall w, List.Mem w p.1 -> w < C.length) /\ p.2 < C.length)
    (hv : forall p, List.Mem p W -> rdV x (evalC x C) (.inr p.2) = f (Found.Pnp2712.readW x (evalC x C) p.1)) :
    (forall p, List.Mem p W -> (forall w, List.Mem w p.1 -> w < (C ++ X).length) /\ p.2 < (C ++ X).length) /\
    (forall p, List.Mem p W -> rdV x (evalC x (C ++ X)) (.inr p.2) = f (Found.Pnp2712.readW x (evalC x (C ++ X)) p.1)) /\
    W.map (fun p => Found.Pnp2712.readW x (evalC x (C ++ X)) p.1) = W.map (fun p => Found.Pnp2712.readW x (evalC x C) p.1) := by
  have hle := Found.Pnp2795.len_le_app C X
  have hrd : forall p, List.Mem p W -> Found.Pnp2712.readW x (evalC x (C ++ X)) p.1 = Found.Pnp2712.readW x (evalC x C) p.1 := by
    intro p hp
    rw [Found.Pnp679.evalC_app]
    obtain ⟨t, ht⟩ := Found.Pnp2764.acc_pre x (evalC x C) X
    rw [ht]
    exact Found.Pnp2712.read_ext x (evalC x C) t p.1 (fun w hw => by rw [Found.Pnp2697.len_evalC]; exact (hWK p hp).1 w hw)
  refine ⟨fun p hp => ⟨fun w hw => Nat.lt_of_lt_of_le ((hWK p hp).1 w hw) hle, Nat.lt_of_lt_of_le (hWK p hp).2 hle⟩,
    fun p hp => ?_, Found.Pnp2712.map_ext_mem _ _ W hrd⟩
  rw [hrd p hp]
  show rdW (evalC x (C ++ X)) p.2 = _
  rw [Found.Pnp2764.pres_app x C X p.2 (hWK p hp).2]
  exact hv p hp

/-- The whole circuit on top of R1 with records R2. -/
def fullR (n L base : Nat) (R1 : Circ) (R2 : List (Prod (List Nat) Nat)) (pts : List (List Bool)) (d : List Bool)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat) (Cd : Circ) : Circ :=
  Found.Pnp2791.decC n L
    (addR (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).1
      (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).2
      (Found.Pnp2787.fillHV n L base R1 (QF (R2.map Found.Pnp2735.prV)) pts d Ch o Ce oe))
    (R2 ++ [recR (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).1
      (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).2])
    Cd

theorem len_addR (C2 : Circ) (FF : List V) (vF : V) : (addR C2 FF vF).length = C2.length + (FF.length + 1) := by
  unfold addR
  rw [Found.Pnp2621.len_app', Found.Pnp2621.len_app']
  rfl

/-- **The tail: fill record and final query on top of C2.** -/
theorem tail_val (x : Nat -> Bool) (n L : Nat) (f : List Bool -> Bool) (C2 : Circ) (FF : List V) (vF : V)
    (hRB : rbL C2.length (FF ++ [vF]))
    (hvF : evV (rdV x (evalC x C2)) vF = f (mapL (evV (rdV x (evalC x C2))) FF))
    (W : List (Prod (List Nat) Nat))
    (hWK : forall p, List.Mem p W -> (forall w, List.Mem w p.1 -> w < C2.length) /\ p.2 < C2.length)
    (hv : forall p, List.Mem p W -> rdV x (evalC x C2) (.inr p.2) = f (Found.Pnp2712.readW x (evalC x C2) p.1))
    (Cd : Circ) (od : Nat) (E : List V) (hE : E = pInF n L (QF ((W ++ [recR C2 FF]).map Found.Pnp2735.prV)) [] L)
    (hCd : forall y : List Bool, y.length = E.length -> rdW (evalC (asg y) Cd) od = PrefL y) :
    rdW (evalC x (Found.Pnp2791.decC n L (addR C2 FF vF) (W ++ [recR C2 FF]) Cd)) ((addR C2 FF vF).length + (E.length + 1) + od) =
      PrefL (pIn n L (Found.Pnp2762.Qps f (W.map (fun p => Found.Pnp2712.readW x (evalC x C2) p.1) ++
        [mapL (evV (rdV x (evalC x C2))) FF])) [] L) := by
  subst hE
  have hle : C2.length ≤ (addR C2 FF vF).length := by rw [len_addR]; exact Nat.le_add_right _ _
  have hK3 : forall p, List.Mem p (W ++ [recR C2 FF]) ->
      (forall w, List.Mem w p.1 -> w < (addR C2 FF vF).length) /\ p.2 < (addR C2 FF vF).length := by
    intro p hp
    cases Found.Pnp2691.mem_app_inv p W [recR C2 FF] hp with
    | inl h => exact ⟨fun w hw => Nat.lt_of_lt_of_le ((hWK p h).1 w hw) hle, Nat.lt_of_lt_of_le (hWK p h).2 hle⟩
    | inr h =>
      rw [Found.Pnp2783.mem_one p _ h, len_addR]
      refine ⟨fun w hw => ?_, ?_⟩
      · have hw' := Found.Pnp2711.rng_lt C2.length _ w hw
        rw [Found.Pnp2694.len_mapL] at hw'
        exact Nat.lt_of_lt_of_le hw' (Nat.add_le_add_left (Nat.le_succ _) _)
      · show C2.length + FF.length < C2.length + (FF.length + 1)
        exact Nat.add_lt_add_left (Nat.lt_succ_self _) _
  have hv3 := Found.Pnp2789.recs_add x f C2 FF vF hRB hvF W hWK hv
  rw [Found.Pnp2791.dec_val x n L f (addR C2 FF vF) (W ++ [recR C2 FF]) hK3 hv3 Cd od hCd,
    Found.Pnp2789.pts_add x C2 FF vF hRB W hWK]

/-- **The output wire of the whole circuit is the gap query.** -/
theorem full_valR (x : Nat -> Bool) (n L base : Nat) (f : List Bool -> Bool) (R1 : Circ) (R2 : List (Prod (List Nat) Nat))
    (ps : List (List Bool)) (hP : R2.map (fun p => Found.Pnp2712.readW x (evalC x R1) p.1) = ps)
    (hWK : forall p, List.Mem p R2 -> (forall w, List.Mem w p.1 -> w < R1.length) /\ p.2 < R1.length)
    (hv : forall p, List.Mem p R2 -> rdV x (evalC x R1) (.inr p.2) = f (Found.Pnp2712.readW x (evalC x R1) p.1))
    (pts : List (List Bool)) (d : List Bool) (hd : d.length = n + 1) (hk : forall y, List.Mem y pts -> y.length = n + 1)
    (hx : forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z)
    (Ch : Circ) (o : Nat) (Ce : Circ) (oe : Nat)
    (hCh : forall y : List Bool, y.length = Found.Pnp2763.pLen n L (QF (R2.map Found.Pnp2735.prV)).length ->
      rdW (evalC (asg y) Ch) o = PrefL y)
    (hCe : forall y, List.Mem y pts -> forall z : List Bool,
      z.length = (Found.Pnp2767.ptE y (Found.Pnp2765.srC n L (QF (R2.map Found.Pnp2735.prV)) Ch o L [] R1).2).length ->
      rdW (evalC (asg z) Ce) oe = Found.Pnp2629.evB z)
    (Cd : Circ) (od : Nat) (E : List V)
    (hE : E = pInF n L (QF ((R2 ++ [recR (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).1
      (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).2]).map Found.Pnp2735.prV)) [] L)
    (hCd : forall y : List Bool, y.length = E.length -> rdW (evalC (asg y) Cd) od = PrefL y) :
    rdW (evalC x (fullR n L base R1 R2 pts d Ch o Ce oe Cd))
        ((addR (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).1
          (Found.Pnp2777.fillH n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe).2
          (Found.Pnp2787.fillHV n L base R1 (QF (R2.map Found.Pnp2735.prV)) pts d Ch o Ce oe)).length + (E.length + 1) + od) =
      PrefL (pIn n L (Found.Pnp2762.Qps f (ps ++
        [Found.Pnp2640.firstD f (toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f ps) L [])) d pts])) [] L) := by
  have hFF := Found.Pnp2781.fill_rounds x n L base f R1 R2 ps hP hWK hv pts d hd hk hx Ch o Ce oe hCh hCe
  have hvF := Found.Pnp2787.fillHV_val x n L base f R1 (QF (R2.map Found.Pnp2735.prV)) pts d hd hk hx Ch o Ce oe
  have hRB := Found.Pnp2795.rb_fill n L base R1 (QF (R2.map Found.Pnp2735.prV)) pts d Ch o Ce oe
  obtain ⟨X, hX⟩ := Found.Pnp2777.fillH_form n L R1 (QF (R2.map Found.Pnp2735.prV)) (Found.Pnp2781.tbF base) pts d Ch o Ce oe
  obtain ⟨hK2, hv2, hP2⟩ := rec_ext x f R1 X R2 hWK hv
  rw [<- hX] at hK2 hv2 hP2
  unfold fullR
  rw [tail_val x n L f _ _ _ hRB hvF R2 hK2 hv2 Cd od E hE hCd, hP2, hP, hFF]

end Found.Pnp2797

#print axioms Found.Pnp2797.rec_ext
#print axioms Found.Pnp2797.len_addR
#print axioms Found.Pnp2797.tail_val
#print axioms Found.Pnp2797.full_valR
