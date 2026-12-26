/-
  T330 piece 2779. found/Pnp2779 -- H67 path (i), piece K6f-21e8: the round records at the end of all rounds.
  iter_valV of Pnp2743 says that the point records of the round circuit iterC read the chosen points. For the fill
  circuit on top of the round circuit the final records must also satisfy the record invariants: every point has
  n + 1 wires, all wires lie inside the round circuit, and the value wire carries the table value f of the point.
  iter_valI is iter_valV with these invariants added to the conclusion (same induction). So the context formulas
  QF of the final records (Pnp2735) read only wires of the round circuit and evaluate to Qps f of the chosen points
  (ctx_val), the context needed by the fill circuit of Pnp2777.
    * iter_valI, ctx_val.
  CIC dependence: none.
-/
import found.Pnp2777
import found.Pnp2750
import found.Pnp2735
namespace Found.Pnp2779
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB)
open Found.Pnp2699 (ptF)
open Found.Pnp2711 (rngC)
open Found.Pnp2636 (amin)
open Found.Pnp2638 (iterP)
open Found.Pnp2741 (roundC roundB)
open Found.Pnp2720 (ofF copyC)
open Found.Pnp2722 (dps len_ofF len_zs dps_len mem_map_inv)
open Found.Pnp2743 (vgF roundP iterC roundB_rbV)

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
  (g : Nat -> List (List Bool)) (hh M : Nat) (y1 : List Bool) (ys : List (List Bool))

/-- **All rounds as one circuit, value wires, with the record invariants at the end.** -/
theorem iter_valI (t0 : Nat) (hC : forall (ps : List (List Bool)), ps.length < t0 -> (forall z, List.Mem z ps -> z.length = n + 1) -> forall (y : List Bool), y.length = n + 1 -> forall m, m < M -> Found.Pnp2727.LSpec n L l f Cf m (ps, y))
    (x : Nat -> Bool) (c : Nat) (y0 : List Bool)
    (hx : forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z)
    (ho : forall (ps : List (List Bool)), ps.length < t0 -> (forall z, List.Mem z ps -> z.length = n + 1) -> forall (y : List Bool), y.length = n + 1 -> forall m, m < M ->
      (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m)
    (hyk : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1) :
    forall (t : Nat) (C : Circ) (Ws : List (Prod (List Nat) Nat)) (ps : List (List Bool)),
      (forall p, List.Mem p Ws -> p.1.length = n + 1) ->
      (forall p, List.Mem p Ws -> (forall w, List.Mem w p.1 -> w < C.length) /\ p.2 < C.length) ->
      (forall p, List.Mem p Ws -> rdV x (evalC x C) (.inr p.2) = f (Found.Pnp2712.readW x (evalC x C) p.1)) ->
      Ws.map (fun p => Found.Pnp2712.readW x (evalC x C) p.1) = ps -> Ws.length + t ≤ t0 ->
      (iterC n L l f Cf base g hh M y1 ys t C Ws).2.map
          (fun p => Found.Pnp2712.readW x (evalC x (iterC n L l f Cf base g hh M y1 ys t C Ws).1) p.1) =
        iterP (fun ps' => amin (Found.Pnp2685.ctrH n L l M c hh f g ps') y0 (y1 :: ys)) t ps /\
      (forall p, List.Mem p (iterC n L l f Cf base g hh M y1 ys t C Ws).2 -> p.1.length = n + 1) /\
      (forall p, List.Mem p (iterC n L l f Cf base g hh M y1 ys t C Ws).2 ->
        (forall w, List.Mem w p.1 -> w < (iterC n L l f Cf base g hh M y1 ys t C Ws).1.length) /\
          p.2 < (iterC n L l f Cf base g hh M y1 ys t C Ws).1.length) /\
      (forall p, List.Mem p (iterC n L l f Cf base g hh M y1 ys t C Ws).2 ->
        rdV x (evalC x (iterC n L l f Cf base g hh M y1 ys t C Ws).1) (.inr p.2) =
          f (Found.Pnp2712.readW x (evalC x (iterC n L l f Cf base g hh M y1 ys t C Ws).1) p.1))
  | 0, _, _, _, hWk, hWK, hv, hP, _ => ⟨hP, hWk, hWK, hv⟩
  | t + 1, C, Ws, ps, hWk, hWK, hv, hP, hWb => by
    have hlen : ps.length = Ws.length := by rw [<- hP]; exact Found.Pnp2694.len_map' _ Ws
    have hpsk : forall z, List.Mem z ps -> z.length = n + 1 := by
      intro z hz
      rw [<- hP] at hz
      obtain ⟨p, hp, e⟩ := mem_map_inv _ Ws z hz
      rw [<- e]
      show (mapL _ (ptF p.1)).length = n + 1
      rw [Found.Pnp2694.len_mapL, Found.Pnp2699.len_ptF]
      exact hWk p hp
    have hps : ps.length < t0 := by
      rw [hlen]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ t)) hWb
    have hsame := Found.Pnp2742.roundC_same n L l f Cf (n + 1) base g hh M ps (dps n Ws.length) Ws hpsk (dps_len n Ws.length)
      (by rw [hlen, dps]; exact (len_ofF _ _).symm) C y1 ys hyk
    generalize hyc : amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 (y1 :: ys) = yc
    have hycm : List.Mem yc (y1 :: ys) := by
      rw [<- hyc]; exact Found.Pnp2636.amin_mem _ y0 (y1 :: ys) (fun h => nomatch h)
    have hyck : yc.length = n + 1 := hyk yc hycm
    have hrv := Found.Pnp2741.round_valV n L l f Cf (n + 1) base Ws ps g hh M (hC ps hps hpsk) x C hWK hv hx hP (ho ps hps hpsk) hT C
      ⟨[], (Found.Owf125.app_nil' _).symm⟩ c y0 y1 ys hyk
    rw [hyc] at hrv
    generalize hR : roundC n L l f Cf (n + 1) base Ws (dps n Ws.length) g hh M C y1 ys = R at hsame
    generalize hB : roundB n L l f Cf (n + 1) base Ws (dps n Ws.length) g hh M C y1 ys = B at hsame
    rw [hsame.1, hsame.2] at hrv
    have hBrb : forall i, RB (evalC x R).length (B i) := by
      intro i
      rw [Found.Pnp2697.len_evalC, <- hR, <- hB]
      exact roundB_rbV n L l f Cf (n + 1) base Ws (dps n Ws.length) g hh M C y1 ys i
    have hcopy : evalC x (R ++ copyC B (n + 1)) = evalC x R ++ yc := by
      rw [Found.Pnp679.evalC_app, <- hyck]
      exact Found.Pnp2720.copy_val x (evalC x R) B hBrb yc (fun i hi => hrv i (by rw [hyck] at hi; exact hi))
    have hpreR : Exists fun rest => evalC x R = evalC x C ++ rest := by
      rw [<- hsame.1]
      unfold roundC
      rw [Found.Pnp679.evalC_app]
      obtain ⟨⟨r1, hr1⟩, _, _⟩ := Found.Pnp2740.all_valV n L l f Cf (n + 1) base Ws ps g hh M (hC ps hps hpsk) x C hWK hv hx hP (ho ps hps hpsk) hT
        (y1 :: ys) C ⟨[], (Found.Owf125.app_nil' _).symm⟩ hyk
      rw [hr1]
      obtain ⟨r2, hr2⟩ := Found.Pnp2703.accC_pre x _ (evalC x C ++ r1)
      exact ⟨r1 ++ r2, by rw [hr2, Found.Owf140.app_assoc']⟩
    obtain ⟨rR, hrR⟩ := hpreR
    have hC' : roundP n L l f Cf base g hh M y1 ys C Ws = (R ++ copyC B (n + 1)) ++ vgF n base R.length := by
      unfold roundP; rw [hR, hB]
    have hstep : iterC n L l f Cf base g hh M y1 ys (t + 1) C Ws =
        iterC n L l f Cf base g hh M y1 ys t ((R ++ copyC B (n + 1)) ++ vgF n base R.length)
          (Ws ++ [(rngC R.length (Found.Pnp2654.zs (n + 1)), R.length + (n + 1))]) := by
      show iterC n L l f Cf base g hh M y1 ys t (roundP n L l f Cf base g hh M y1 ys C Ws)
          (Ws ++ [(rngC (roundC n L l f Cf (n + 1) base Ws (dps n Ws.length) g hh M C y1 ys).length (Found.Pnp2654.zs (n + 1)),
            (roundC n L l f Cf (n + 1) base Ws (dps n Ws.length) g hh M C y1 ys).length + (n + 1))]) = _
      rw [hC', hR]
    have hiter : iterP (fun ps' => amin (Found.Pnp2685.ctrH n L l M c hh f g ps') y0 (y1 :: ys)) (t + 1) ps =
        iterP (fun ps' => amin (Found.Pnp2685.ctrH n L l M c hh f g ps') y0 (y1 :: ys)) t (ps ++ [yc]) := by
      show iterP _ t (ps ++ [amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 (y1 :: ys)]) = _
      rw [hyc]
    rw [hstep, hiter]
    have hlR : (evalC x R).length = R.length := Found.Pnp2697.len_evalC x R
    have hlC : (evalC x C).length = C.length := Found.Pnp2697.len_evalC x C
    have hCR : C.length ≤ R.length := by
      rw [<- hlR, <- hlC, hrR, Found.Pnp2621.len_app']; exact Nat.le_add_right _ _
    have hlen' : (R ++ copyC B (n + 1)).length = R.length + (n + 1) := by
      rw [Found.Pnp2621.len_app']
      unfold copyC
      rw [len_ofF]
    have hrd : mapL (evV (rdV x (evalC x R ++ (yc ++ [f yc])))) (ptF (rngC R.length (Found.Pnp2654.zs (n + 1)))) = yc := by
      have h2 := Found.Pnp2720.copy_read x (evalC x R) yc [f yc] (n + 1) hyck
      rw [hlR] at h2
      exact h2
    have hval : evalC x ((R ++ copyC B (n + 1)) ++ vgF n base R.length) = evalC x R ++ (yc ++ [f yc]) := by
      rw [Found.Pnp679.evalC_app, hcopy]
      have hm : evV (rdV x (evalC x R ++ yc)) (Found.Pnp2694.mxI (n + 1) base (ptF (rngC R.length (Found.Pnp2654.zs (n + 1))))) = f yc := by
        have hl : (ptF (rngC R.length (Found.Pnp2654.zs (n + 1)))).length = n + 1 := by
          rw [Found.Pnp2699.len_ptF, Found.Pnp2711.len_rngC, len_zs]
        rw [Found.Pnp2694.ev_mxI _ (n + 1) base _ hl, Found.Pnp2699.map_mapL]
        have h3 := Found.Pnp2720.copy_read x (evalC x R) yc [] (n + 1) hyck
        rw [Found.Owf125.app_nil', hlR] at h3
        show x (base + Found.Pnp2694.idx (mapL (evV (rdV x (evalC x R ++ yc))) (ptF (rngC R.length (Found.Pnp2654.zs (n + 1)))))) = f yc
        rw [h3]
        exact hx yc hyck
      show (evalC x R ++ yc) ++ [evV (rdV x (evalC x R ++ yc)) (Found.Pnp2694.mxI (n + 1) base (ptF (rngC R.length (Found.Pnp2654.zs (n + 1)))))] = _
      rw [hm, Found.Owf140.app_assoc']
    have hlen2 : ((R ++ copyC B (n + 1)) ++ vgF n base R.length).length = R.length + (n + 1) + 1 := by
      rw [Found.Pnp2621.len_app', hlen']
      rfl
    have hgrow : R.length + (n + 1) ≤ R.length + (n + 1) + 1 := Nat.le_succ _
    have hold : forall p, List.Mem p Ws -> Found.Pnp2712.readW x (evalC x R ++ (yc ++ [f yc])) p.1 = Found.Pnp2712.readW x (evalC x C) p.1 := by
      intro p hp
      rw [hrR, Found.Owf140.app_assoc']
      exact Found.Pnp2712.read_ext x (evalC x C) (rR ++ (yc ++ [f yc])) p.1 (fun w hw => by rw [hlC]; exact (hWK p hp).1 w hw)
    apply iter_valI t0 hC x c y0 hx ho hT hyk t
    · intro p hp
      cases Found.Pnp2691.mem_app_inv _ _ _ hp with
      | inl h => exact hWk p h
      | inr h =>
        cases h with
        | head => exact (Found.Pnp2711.len_rngC _ _).trans (len_zs (n + 1))
        | tail _ h' => exact nomatch h'
    · intro p hp
      rw [hlen2]
      cases Found.Pnp2691.mem_app_inv _ _ _ hp with
      | inl h =>
        have hle : C.length ≤ R.length + (n + 1) + 1 := Nat.le_trans hCR (Nat.le_trans (Nat.le_add_right _ _) hgrow)
        exact ⟨fun w hw => Nat.lt_of_lt_of_le ((hWK p h).1 w hw) hle, Nat.lt_of_lt_of_le (hWK p h).2 hle⟩
      | inr h =>
        cases h with
        | head =>
          refine ⟨fun w hw => ?_, Nat.lt_succ_self _⟩
          have := Found.Pnp2711.rng_lt R.length (Found.Pnp2654.zs (n + 1)) w hw
          rw [len_zs] at this
          exact Nat.lt_of_lt_of_le this hgrow
        | tail _ h' => exact nomatch h'
    · intro p hp
      rw [hval]
      cases Found.Pnp2691.mem_app_inv _ _ _ hp with
      | inl h =>
        rw [hold p h, <- hv p h]
        show rdW (evalC x R ++ (yc ++ [f yc])) p.2 = rdW (evalC x C) p.2
        rw [hrR, Found.Owf140.app_assoc']
        exact Found.Pnp679.nthW_app _ _ _ (by rw [hlC]; exact (hWK p h).2)
      | inr h =>
        cases h with
        | head =>
          show rdW (evalC x R ++ (yc ++ [f yc])) (R.length + (n + 1)) = f (Found.Pnp2712.readW x (evalC x R ++ (yc ++ [f yc])) (rngC R.length (Found.Pnp2654.zs (n + 1))))
          unfold Found.Pnp2712.readW
          rw [hrd]
          have h4 := Found.Pnp2739.rdW_at (f yc) yc [] (evalC x R)
          rw [hlR, hyck] at h4
          exact h4
        | tail _ h' => exact nomatch h'
    · rw [Found.Pnp2712.map_app', hval]
      have h1 : Ws.map (fun p => Found.Pnp2712.readW x (evalC x R ++ (yc ++ [f yc])) p.1) = ps := by
        rw [<- hP]
        exact Found.Pnp2712.map_ext_mem _ _ Ws hold
      rw [h1]
      show ps ++ [Found.Pnp2712.readW x (evalC x R ++ (yc ++ [f yc])) (rngC R.length (Found.Pnp2654.zs (n + 1)))] = ps ++ [yc]
      unfold Found.Pnp2712.readW
      rw [hrd]
    · rw [Found.Pnp2726.len_app1, Nat.add_assoc, Nat.add_comm 1 t]
      exact hWb
end

/-- **The context formulas of the final records.** -/
theorem ctx_val (x : Nat -> Bool) (f : List Bool -> Bool) (C : Circ) (W : List (Prod (List Nat) Nat))
    (hv : forall p, List.Mem p W -> rdV x (evalC x C) (.inr p.2) = f (Found.Pnp2712.readW x (evalC x C) p.1)) :
    mapL (evV (rdV x (evalC x C))) (Found.Pnp2696.QF (W.map Found.Pnp2735.prV)) =
      Found.Pnp2762.Qps f (W.map (fun p => Found.Pnp2712.readW x (evalC x C) p.1)) :=
  Found.Pnp2735.ev_QV (rdV x (evalC x C)) f W hv

end Found.Pnp2779

#print axioms Found.Pnp2779.iter_valI
#print axioms Found.Pnp2779.ctx_val
