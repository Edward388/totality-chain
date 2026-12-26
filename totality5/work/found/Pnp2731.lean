/-
  T330 piece 2731. found/Pnp2731 -- H67 path (i), piece K6f-18e: all rounds, locally.
  The local form of Pnp2722.iter_val: the point wires of the t-round circuit read the rounds
  iterP (amin (ctrH ps')) t ps when the counter spec (Pnp2727.LSpec) and the output wire bound hold only at hash
  lengths m < M and at questions (ps', y) with fewer than t0 points of length n + 1, and |Ws| + t <= t0 (iter_valL).
  This is the shape the bounded circuit choice of the P/poly hypothesis (Pnp2682.CSpecB, Pnp2727.lspec_of_B) gives.
    * iter_valL.
  CIC dependence: none.
-/
import found.Pnp2730
namespace Found.Pnp2731
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB)
open Found.Pnp2699 (ptF)
open Found.Pnp2711 (rngC)
open Found.Pnp2636 (amin)
open Found.Pnp2638 (iterP)
open Found.Pnp2718 (roundC roundB bitAt)
open Found.Pnp2720 (ofF copyC)
open Found.Pnp2722 (dps len_ofF len_zs dps_len mem_map_inv roundP iterC)

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
  (g : Nat -> List (List Bool)) (hh M : Nat) (y1 : List Bool) (ys : List (List Bool))

theorem iter_valL (t0 : Nat) (hC : forall (ps : List (List Bool)), ps.length < t0 -> (forall z, List.Mem z ps -> z.length = n + 1) -> forall (y : List Bool), y.length = n + 1 -> forall m, m < M -> Found.Pnp2727.LSpec n L l f Cf m (ps, y))
    (x : Nat -> Bool) (c : Nat) (y0 : List Bool)
    (hx : forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z)
    (ho : forall (ps : List (List Bool)), ps.length < t0 -> (forall z, List.Mem z ps -> z.length = n + 1) -> forall (y : List Bool), y.length = n + 1 -> forall m, m < M ->
      (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m)
    (hyk : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1) :
    forall (t : Nat) (C : Circ) (Ws : List (List Nat)) (ps : List (List Bool)),
      (forall ws, List.Mem ws Ws -> ws.length = n + 1) ->
      (forall ws, List.Mem ws Ws -> forall w, List.Mem w ws -> w < C.length) ->
      Ws.map (Found.Pnp2712.readW x (evalC x C)) = ps -> Ws.length + t ≤ t0 ->
      (iterC n L l f Cf base g hh M y1 ys t C Ws).2.map
          (Found.Pnp2712.readW x (evalC x (iterC n L l f Cf base g hh M y1 ys t C Ws).1)) =
        iterP (fun ps' => amin (Found.Pnp2685.ctrH n L l M c hh f g ps') y0 (y1 :: ys)) t ps
  | 0, _, _, _, _, _, hP, _ => hP
  | t + 1, C, Ws, ps, hWk, hWK, hP, hWb => by
    have hlen : ps.length = Ws.length := by rw [<- hP]; exact Found.Pnp2694.len_map' _ Ws
    have hpsk : forall z, List.Mem z ps -> z.length = n + 1 := by
      intro z hz
      rw [<- hP] at hz
      obtain ⟨ws, hws, e⟩ := mem_map_inv _ Ws z hz
      rw [<- e]
      show (mapL _ (ptF ws)).length = n + 1
      rw [Found.Pnp2694.len_mapL, Found.Pnp2699.len_ptF]
      exact hWk ws hws
    have hps : ps.length < t0 := by
      rw [hlen]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ t)) hWb
    have hsame := Found.Pnp2719.roundC_same n L l f Cf (n + 1) base g hh M ps (dps n Ws.length) Ws hpsk (dps_len n Ws.length)
      (by rw [hlen, dps]; exact (len_ofF _ _).symm) C y1 ys hyk
    generalize hyc : amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 (y1 :: ys) = yc
    have hycm : List.Mem yc (y1 :: ys) := by
      rw [<- hyc]; exact Found.Pnp2636.amin_mem _ y0 (y1 :: ys) (fun h => nomatch h)
    have hyck : yc.length = n + 1 := hyk yc hycm
    have hrv := Found.Pnp2730.round_valL n L l f Cf (n + 1) base Ws ps g hh M (hC ps hps hpsk) x C hWk hWK hx hP (ho ps hps hpsk) hT C
      ⟨[], (Found.Owf125.app_nil' _).symm⟩ c y0 y1 ys hyk
    rw [hyc] at hrv
    generalize hR : roundC n L l f Cf (n + 1) base Ws (dps n Ws.length) g hh M C y1 ys = R at hsame
    generalize hB : roundB n L l f Cf (n + 1) base Ws (dps n Ws.length) g hh M C y1 ys = B at hsame
    rw [hsame.1, hsame.2] at hrv
    have hBrb : forall i, RB (evalC x R).length (B i) := by
      intro i
      rw [Found.Pnp2697.len_evalC, <- hR, <- hB]
      exact Found.Pnp2721.roundB_rb n L l f Cf (n + 1) base Ws (dps n Ws.length) g hh M C y1 ys i
    have hcopy : evalC x (R ++ copyC B (n + 1)) = evalC x R ++ yc := by
      rw [Found.Pnp679.evalC_app, <- hyck]
      exact Found.Pnp2720.copy_val x (evalC x R) B hBrb yc (fun i hi => hrv i (by rw [hyck] at hi; exact hi))
    have hpreR : Exists fun rest => evalC x R = evalC x C ++ rest := by
      rw [<- hsame.1]
      unfold roundC
      rw [Found.Pnp679.evalC_app]
      obtain ⟨⟨r1, hr1⟩, _, _⟩ := Found.Pnp2729.all_valL n L l f Cf (n + 1) base Ws ps g hh M (hC ps hps hpsk) x C hWk hWK hx hP (ho ps hps hpsk) hT
        (y1 :: ys) C ⟨[], (Found.Owf125.app_nil' _).symm⟩ hyk
      rw [hr1]
      obtain ⟨r2, hr2⟩ := Found.Pnp2703.accC_pre x _ (evalC x C ++ r1)
      exact ⟨r1 ++ r2, by rw [hr2, Found.Owf140.app_assoc']⟩
    obtain ⟨rR, hrR⟩ := hpreR
    have hC' : roundP n L l f Cf base g hh M y1 ys C Ws = R ++ copyC B (n + 1) := by
      unfold roundP; rw [hR, hB]
    have hstep : iterC n L l f Cf base g hh M y1 ys (t + 1) C Ws =
        iterC n L l f Cf base g hh M y1 ys t (R ++ copyC B (n + 1)) (Ws ++ [rngC R.length (Found.Pnp2654.zs (n + 1))]) := by
      show iterC n L l f Cf base g hh M y1 ys t (roundP n L l f Cf base g hh M y1 ys C Ws)
          (Ws ++ [rngC (roundC n L l f Cf (n + 1) base Ws (dps n Ws.length) g hh M C y1 ys).length (Found.Pnp2654.zs (n + 1))]) = _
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
    apply iter_valL t0 hC x c y0 hx ho hT hyk t
    · intro ws hws
      cases Found.Pnp2691.mem_app_inv _ _ _ hws with
      | inl h => exact hWk ws h
      | inr h =>
        cases h with
        | head => exact (Found.Pnp2711.len_rngC _ _).trans (len_zs (n + 1))
        | tail _ h' => exact nomatch h'
    · intro ws hws w hw
      rw [hlen']
      cases Found.Pnp2691.mem_app_inv _ _ _ hws with
      | inl h => exact Nat.lt_of_lt_of_le (hWK ws h w hw) (Nat.le_trans hCR (Nat.le_add_right _ _))
      | inr h =>
        cases h with
        | head =>
          have := Found.Pnp2711.rng_lt R.length (Found.Pnp2654.zs (n + 1)) w hw
          rw [len_zs] at this
          exact this
        | tail _ h' => exact nomatch h'
    · rw [Found.Pnp2712.map_app', hcopy]
      have h1 : Ws.map (Found.Pnp2712.readW x (evalC x R ++ yc)) = ps := by
        rw [<- hP, hrR, Found.Owf140.app_assoc']
        exact Found.Pnp2712.map_ext_mem _ _ Ws (fun ws hws => Found.Pnp2712.read_ext x (evalC x C) (rR ++ yc) ws
          (fun w hw => by rw [hlC]; exact hWK ws hws w hw))
      rw [h1]
      have h2 := Found.Pnp2720.copy_read x (evalC x R) yc [] (n + 1) hyck
      rw [Found.Owf125.app_nil', hlR] at h2
      show ps ++ [Found.Pnp2712.readW x (evalC x R ++ yc) (rngC R.length (Found.Pnp2654.zs (n + 1)))] = ps ++ [yc]
      unfold Found.Pnp2712.readW
      rw [h2]
    · rw [Found.Pnp2726.len_app1, Nat.add_assoc, Nat.add_comm 1 t]
      exact hWb
end

end Found.Pnp2731

#print axioms Found.Pnp2731.iter_valL
