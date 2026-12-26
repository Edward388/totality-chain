/-
  T330 piece 2722. found/Pnp2722 -- H67 path (i), piece K6f-16c2: all rounds as one circuit.
  iterC t C Ws runs t rounds: each round appends the round circuit of Pnp2718 (built with the fixed stand-in point
  list dps |Ws|, so the circuit does not depend on the input, Pnp2719) and the copy gates of the chosen point
  (Pnp2720, Pnp2721), and adds the copy wires to the point wire list. If Ws reads the points ps, then after t rounds
  the point wires read exactly iterP (amin (ctrH ps') y0 (y1 :: ys)) t ps, the rounds of Pnp2685 (iter_val).
    * dps, len_ofF, len_zs, dps_len, mem_map_inv, roundP, iterC, iter_val.
  CIC dependence: none.
-/
import found.Pnp2721
namespace Found.Pnp2722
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

/-- A stand-in point list of s points of length n + 1. -/
def dps (n s : Nat) : List (List Bool) := ofF (fun _ => Found.Pnp2654.zs (n + 1)) s

theorem len_ofF {A : Type} : forall (k : Nat) (h : Nat -> A), (ofF h k).length = k
  | 0, _ => rfl
  | k + 1, h => congrArg (· + 1) (len_ofF k (fun i => h (i + 1)))

theorem len_zs : forall k, (Found.Pnp2654.zs k).length = k
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (len_zs k)

theorem dps_len (n s : Nat) : forall z, List.Mem z (dps n s) -> z.length = n + 1 :=
  Found.Pnp2720.mem_ofF (fun z : List Bool => z.length = n + 1) s _ (fun _ => len_zs (n + 1))

theorem mem_map_inv {A B : Type} (h : A -> B) : forall (l : List A) (b : B), List.Mem b (l.map h) ->
    Exists fun a => List.Mem a l /\ h a = b
  | [], _, hb => nomatch hb
  | a :: l, b, hb => by
    cases hb with
    | head => exact ⟨a, .head _, rfl⟩
    | tail _ hb' =>
      obtain ⟨a', ha', e⟩ := mem_map_inv h l b hb'
      exact ⟨a', .tail _ ha', e⟩

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat)
  (g : Nat -> List (List Bool)) (hh M : Nat) (y1 : List Bool) (ys : List (List Bool))

/-- One round on C with point wires Ws: the round circuit and the copy gates. -/
def roundP (C : Circ) (Ws : List (List Nat)) : Circ :=
  roundC n L l f Cf (n + 1) base Ws (dps n Ws.length) g hh M C y1 ys ++
    copyC (roundB n L l f Cf (n + 1) base Ws (dps n Ws.length) g hh M C y1 ys) (n + 1)

/-- t rounds. -/
def iterC : Nat -> Circ -> List (List Nat) -> Prod Circ (List (List Nat))
  | 0, C, Ws => (C, Ws)
  | t + 1, C, Ws => iterC t (roundP n L l f Cf base g hh M y1 ys C Ws)
      (Ws ++ [rngC (roundC n L l f Cf (n + 1) base Ws (dps n Ws.length) g hh M C y1 ys).length (Found.Pnp2654.zs (n + 1))])

/-- **All rounds as one circuit.** -/
theorem iter_val (hC : Found.Pnp2679.CSpec n L l f Cf) (x : Nat -> Bool) (c : Nat) (y0 : List Bool)
    (hx : forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z)
    (ho : forall (ps : List (List Bool)) (y : List Bool) m,
      (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m)
    (hyk : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1) :
    forall (t : Nat) (C : Circ) (Ws : List (List Nat)) (ps : List (List Bool)),
      (forall ws, List.Mem ws Ws -> ws.length = n + 1) ->
      (forall ws, List.Mem ws Ws -> forall w, List.Mem w ws -> w < C.length) ->
      Ws.map (Found.Pnp2712.readW x (evalC x C)) = ps ->
      (iterC n L l f Cf base g hh M y1 ys t C Ws).2.map
          (Found.Pnp2712.readW x (evalC x (iterC n L l f Cf base g hh M y1 ys t C Ws).1)) =
        iterP (fun ps' => amin (Found.Pnp2685.ctrH n L l M c hh f g ps') y0 (y1 :: ys)) t ps
  | 0, _, _, _, _, _, hP => hP
  | t + 1, C, Ws, ps, hWk, hWK, hP => by
    have hlen : ps.length = Ws.length := by rw [<- hP]; exact Found.Pnp2694.len_map' _ Ws
    have hpsk : forall z, List.Mem z ps -> z.length = n + 1 := by
      intro z hz
      rw [<- hP] at hz
      obtain ⟨ws, hws, e⟩ := mem_map_inv _ Ws z hz
      rw [<- e]
      show (mapL _ (ptF ws)).length = n + 1
      rw [Found.Pnp2694.len_mapL, Found.Pnp2699.len_ptF]
      exact hWk ws hws
    have hsame := Found.Pnp2719.roundC_same n L l f Cf (n + 1) base g hh M ps (dps n Ws.length) Ws hpsk (dps_len n Ws.length)
      (by rw [hlen, dps]; exact (len_ofF _ _).symm) C y1 ys hyk
    generalize hyc : amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 (y1 :: ys) = yc
    have hycm : List.Mem yc (y1 :: ys) := by
      rw [<- hyc]; exact Found.Pnp2636.amin_mem _ y0 (y1 :: ys) (fun h => nomatch h)
    have hyck : yc.length = n + 1 := hyk yc hycm
    have hrv := Found.Pnp2718.round_val n L l f Cf (n + 1) base Ws ps g hh M hC x C hWk hWK hx hP (ho ps) hT C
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
      obtain ⟨⟨r1, hr1⟩, _, _⟩ := Found.Pnp2717.all_val n L l f Cf (n + 1) base Ws ps g hh M hC x C hWk hWK hx hP (ho ps) hT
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
    apply iter_val hC x c y0 hx ho hT hyk t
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
end

end Found.Pnp2722

#print axioms Found.Pnp2722.len_ofF
#print axioms Found.Pnp2722.len_zs
#print axioms Found.Pnp2722.dps_len
#print axioms Found.Pnp2722.mem_map_inv
#print axioms Found.Pnp2722.iter_val
