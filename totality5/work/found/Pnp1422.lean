/-
  T330 piece 1422. found/Pnp1422 -- placing the two claims for the window check (route (a)-2, step
  (viii), PNP_MAP note 91 progress 82): on the base B = R + 16 the window check needs the claim entry of
  segment 0 at B + 0 and the high chunk of its source cell at B + 2, and those of segment 1 at B + 14
  and B + 17. ClmPlAt runs the claim reader FSrcAt (Pnp1417) with the claim slot bits c0 and the high
  chunk slot bits h, moves its outputs R + 9, R + 11 onto R + 16, R + 18 (MvcAt, Pnp1420), then the
  same with c1 onto R + 30, R + 33. clmpl_run: the run ends at tg2 e Nn L0 L1 (Nn when a claim entry
  is refused); when both entries give fields f0, f1 the four targets hold L0, the high chunk at
  rA h f0, L1 and the high chunk at rA h f1, the work registers are empty again, the supply and the
  node number are kept, every other register from R + 12 on and every register outside R .. R + 49 is
  kept).

  tg2, ClmPlAt; clmpl_run.
    * tg2, ClmPlAt; clmpl_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1421

namespace Found.Pnp1422

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA)
open Found.Pnp1325 (nb)
open Found.Pnp1357 (fixC tgtC)
open Found.Pnp1417 (FSrcAt fsrc_run)
open Found.Pnp1420 (MvcAt mvc_run)

/-- The end of the two claim reads. -/
def tg2 (e Nn : Nat) : Option (List Bool) -> Option (List Bool) -> Nat
  | none, _ => Nn
  | some _, o1 => tgtC e Nn o1

structure ClmPlAt (q : List IIns) (o k R a1 a2 a3 m1 m2 e1 b1 b2 b3 n1 n2 n3 n4 e2 d1 d2 d3 p1 p2 e3 c1' c2' c3' c4' e Nn : Nat)
    (c0 c1 h : List Bool) : Prop where
  f0 : FSrcAt q o k R a1 a2 a3 m1 m2 e1 Nn c0 h
  v0 : MvcAt q e1 (R + 9) (R + 16) (R + 8) n2 n1
  w0 : MvcAt q n2 (R + 11) (R + 18) (R + 8) b1 n3
  f1 : FSrcAt q b1 k R b2 b3 n4 d1 d2 e2 Nn c1 h
  v1 : MvcAt q e2 (R + 9) (R + 30) (R + 8) p2 p1
  w1 : MvcAt q p2 (R + 11) (R + 33) (R + 8) e d3

theorem clmpl_run (xs : List (List Bool)) (q : List IIns)
    (o k R a1 a2 a3 m1 m2 e1 b1 b2 b3 n1 n2 n3 n4 e2 d1 d2 d3 p1 p2 e3 c1' c2' c3' c4' e Nn : Nat) (c0 c1 h : List Bool)
    (he : ClmPlAt q o k R a1 a2 a3 m1 m2 e1 b1 b2 b3 n1 n2 n3 n4 e2 d1 d2 d3 p1 p2 e3 c1' c2' c3' c4' e Nn c0 c1 h)
    (W : Nat) (p : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h6 : x (R + 6) = p) (h7 : x (R + 7) = []) (h8 : x (R + 8) = [])
    (h9 : x (R + 9) = []) (h10 : x (R + 10) = []) (h11 : x (R + 11) = [])
    (t16 : x (R + 16) = []) (t18 : x (R + 18) = []) (t30 : x (R + 30) = []) (t33 : x (R + 33) = []) :
    Exists fun N => Exists fun y =>
      IRuns xs q N o x (tg2 e Nn (fixC (rdL xs k (binV (rA c0 p)) W [])) (fixC (rdL xs k (binV (rA c1 p)) W []))) y /\
      (forall f0 f1, fixC (rdL xs k (binV (rA c0 p)) W []) = some f0 -> fixC (rdL xs k (binV (rA c1 p)) W []) = some f1 ->
        y (R + 16) = rdL xs k (binV (rA c0 p)) W [] /\ y (R + 18) = rdL xs k (binV (rA h f0)) W [] /\
        y (R + 30) = rdL xs k (binV (rA c1 p)) W [] /\ y (R + 33) = rdL xs k (binV (rA h f1)) W [] /\
        y (R + 1) = [] /\ y (R + 2) = [] /\ y (R + 3) = [] /\ y (R + 4) = [] /\ y (R + 5) = onesL W /\
        y (R + 6) = p /\ y (R + 7) = [] /\ y (R + 8) = [] /\ y (R + 9) = [] /\ y (R + 10) = [] /\ y (R + 11) = [] /\
        (forall c, Nat.ble 12 c = true -> Nat.beq c 16 = false -> Nat.beq c 18 = false -> Nat.beq c 30 = false ->
          Nat.beq c 33 = false -> y (R + c) = x (R + c)) /\
        (forall i, i < R \/ R + 50 <= i -> y i = x i)) := by
  have frc : forall i c, (i < R \/ R + 12 <= i) -> Nat.ble (c + 1) 12 = true -> Nat.beq i (R + c) = false :=
    fun i c hi hc => Found.Pnp1417.fr12 R i c hc hi
  have c12 : forall c, Nat.ble 12 c = true -> (R + c < R \/ R + 12 <= R + c) := fun c hc =>
    Or.inr (Nat.add_le_add_left (Nat.le_of_ble_eq_true hc) R)
  obtain ⟨N1, y1, _, R1, l9, l6, ok1, k1⟩ := fsrc_run xs q o k R a1 a2 a3 m1 m2 e1 Nn c0 h he.f0 W p x
    g1 g2 g3 g4 h5 h6 h7 h8 h9 h10 h11
  cases hf0 : fixC (rdL xs k (binV (rA c0 p)) W []) with
  | none =>
    rw [hf0] at R1
    exact ⟨N1, y1, R1, fun f0 _ h0 _ => nomatch h0⟩
  | some f0 =>
    rw [hf0] at R1
    obtain ⟨o11, o5, o1, o2, o3, o4, o7, o8, o10⟩ := ok1 f0 hf0
    have k1c : forall c, Nat.ble 12 c = true -> y1 (R + c) = x (R + c) := fun c hc => k1 _ (c12 c hc)
    obtain ⟨N2, y2, _, R2, a9, b16, t2, k2⟩ := mvc_run xs q e1 (R + 9) (R + 16) (R + 8) n2 n1 he.v0
      (nb R 9 8 rfl) (nb R 16 8 rfl) (nb R 9 16 rfl) _ [] y1 l9 (by rw [k1c 16 rfl]; exact t16) o8
    obtain ⟨N3, y3, _, R3, a11, b18, t3, k3⟩ := mvc_run xs q n2 (R + 11) (R + 18) (R + 8) b1 n3 he.w0
      (nb R 11 8 rfl) (nb R 18 8 rfl) (nb R 11 18 rfl) (rdL xs k (binV (rA h f0)) W []) [] y2
      (by rw [k2 _ (nb R 11 9 rfl) (nb R 11 16 rfl) (nb R 11 8 rfl)]; exact o11)
      (by rw [k2 _ (nb R 18 9 rfl) (nb R 18 16 rfl) (nb R 18 8 rfl), k1c 18 rfl]; exact t18) t2
    have p23 : forall c, Nat.beq c 8 = false -> Nat.beq c 9 = false -> Nat.beq c 11 = false -> Nat.beq c 16 = false ->
        Nat.beq c 18 = false -> y3 (R + c) = y1 (R + c) := fun c a b d f g => by
      rw [k3 _ (nb R c 11 d) (nb R c 18 g) (nb R c 8 a), k2 _ (nb R c 9 b) (nb R c 16 f) (nb R c 8 a)]
    obtain ⟨N4, y4, _, R4, m9, m6, ok4, k4⟩ := fsrc_run xs q b1 k R b2 b3 n4 d1 d2 e2 Nn c1 h he.f1 W p y3
      ((p23 1 rfl rfl rfl rfl rfl).trans o1) ((p23 2 rfl rfl rfl rfl rfl).trans o2) ((p23 3 rfl rfl rfl rfl rfl).trans o3)
      ((p23 4 rfl rfl rfl rfl rfl).trans o4) ((p23 5 rfl rfl rfl rfl rfl).trans o5) ((p23 6 rfl rfl rfl rfl rfl).trans l6)
      ((p23 7 rfl rfl rfl rfl rfl).trans o7) t3 (by rw [k3 _ (nb R 9 11 rfl) (nb R 9 18 rfl) (nb R 9 8 rfl)]; exact a9)
      ((p23 10 rfl rfl rfl rfl rfl).trans o10) a11
    cases hf1 : fixC (rdL xs k (binV (rA c1 p)) W []) with
    | none =>
      rw [hf1] at R4
      exact ⟨N1 + N2 + N3 + N4, y4, iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _
        (iruns_seq xs q _ _ _ _ _ _ _ _ R1 R2) R3) R4, fun _ _ _ h1 => nomatch h1⟩
    | some f1 =>
      rw [hf1] at R4
      obtain ⟨q11, q5, q1, q2, q3, q4, q7, q8, q10⟩ := ok4 f1 hf1
      have k4c : forall c, Nat.ble 12 c = true -> y4 (R + c) = y3 (R + c) := fun c hc => k4 _ (c12 c hc)
      obtain ⟨N5, y5, _, R5, r9, b30, t5, k5⟩ := mvc_run xs q e2 (R + 9) (R + 30) (R + 8) p2 p1 he.v1
        (nb R 9 8 rfl) (nb R 30 8 rfl) (nb R 9 30 rfl) _ [] y4 m9
        (by rw [k4c 30 rfl, p23 30 rfl rfl rfl rfl rfl, k1c 30 rfl]; exact t30) q8
      obtain ⟨N6, y, _, R6, r11, b33, t6, k6⟩ := mvc_run xs q p2 (R + 11) (R + 33) (R + 8) e d3 he.w1
        (nb R 11 8 rfl) (nb R 33 8 rfl) (nb R 11 33 rfl) (rdL xs k (binV (rA h f1)) W []) [] y5
        (by rw [k5 _ (nb R 11 9 rfl) (nb R 11 30 rfl) (nb R 11 8 rfl)]; exact q11)
        (by rw [k5 _ (nb R 33 9 rfl) (nb R 33 30 rfl) (nb R 33 8 rfl), k4c 33 rfl, p23 33 rfl rfl rfl rfl rfl, k1c 33 rfl]
            exact t33) t5
      have p56 : forall c, Nat.beq c 8 = false -> Nat.beq c 9 = false -> Nat.beq c 11 = false -> Nat.beq c 30 = false ->
          Nat.beq c 33 = false -> y (R + c) = y4 (R + c) := fun c a b d f g => by
        rw [k6 _ (nb R c 11 d) (nb R c 33 g) (nb R c 8 a), k5 _ (nb R c 9 b) (nb R c 30 f) (nb R c 8 a)]
      have nb12 : forall c d, Nat.ble 12 c = true -> Nat.ble (d + 1) 12 = true -> Nat.beq c d = false := fun c d hc hd => by
        cases hb : Nat.beq c d with
        | false => rfl
        | true =>
          have e' := Nat.eq_of_beq_eq_true hb
          rw [e'] at hc
          exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hd) (Nat.le_of_ble_eq_true hc)) (Nat.lt_irrefl d)
      refine ⟨N1 + N2 + N3 + N4 + N5 + N6, y, ?_, fun f0' f1' h0 h1 => ?_⟩
      · exact iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _
          (iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _ R1 R2) R3) R4) R5) R6
      · have e0 : f0' = f0 := by cases h0; rfl
        have e1' : f1' = f1 := by cases h1; rfl
        rw [e0, e1']
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [p56 16 rfl rfl rfl rfl rfl, k4c 16 rfl, k3 _ (nb R 16 11 rfl) (nb R 16 18 rfl) (nb R 16 8 rfl), b16]
          exact Found.Pnp1294.app_nil2 _
        · rw [p56 18 rfl rfl rfl rfl rfl, k4c 18 rfl, b18]; exact Found.Pnp1294.app_nil2 _
        · rw [k6 _ (nb R 30 11 rfl) (nb R 30 33 rfl) (nb R 30 8 rfl), b30]; exact Found.Pnp1294.app_nil2 _
        · rw [b33]; exact Found.Pnp1294.app_nil2 _
        · exact (p56 1 rfl rfl rfl rfl rfl).trans q1
        · exact (p56 2 rfl rfl rfl rfl rfl).trans q2
        · exact (p56 3 rfl rfl rfl rfl rfl).trans q3
        · exact (p56 4 rfl rfl rfl rfl rfl).trans q4
        · exact (p56 5 rfl rfl rfl rfl rfl).trans q5
        · exact (p56 6 rfl rfl rfl rfl rfl).trans m6
        · exact (p56 7 rfl rfl rfl rfl rfl).trans q7
        · exact t6
        · rw [k6 _ (nb R 9 11 rfl) (nb R 9 33 rfl) (nb R 9 8 rfl)]; exact r9
        · exact (p56 10 rfl rfl rfl rfl rfl).trans q10
        · exact r11
        · intro c hc h16 h18 h30 h33
          rw [p56 c (nb12 c 8 hc rfl) (nb12 c 9 hc rfl) (nb12 c 11 hc rfl) h30 h33, k4c c hc,
            p23 c (nb12 c 8 hc rfl) (nb12 c 9 hc rfl) (nb12 c 11 hc rfl) h16 h18, k1c c hc]
        · intro i hi
          have hi12 : i < R \/ R + 12 <= i := by
            cases hi with
            | inl hl => exact Or.inl hl
            | inr hr => exact Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 12 <= 50) R) hr)
          have f : forall d, Nat.ble (d + 1) 50 = true -> Nat.beq i (R + d) = false := fun d hd => by
            cases hi with
            | inl hl => exact Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le hl (Nat.le_add_right R d))
            | inr hr => exact Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.le_of_ble_eq_true hd) R) hr)
          rw [k6 i (f 11 rfl) (f 33 rfl) (f 8 rfl), k5 i (f 9 rfl) (f 30 rfl) (f 8 rfl), k4 i hi12,
            k3 i (f 11 rfl) (f 18 rfl) (f 8 rfl), k2 i (f 9 rfl) (f 16 rfl) (f 8 rfl), k1 i hi12]

end Found.Pnp1422

#print axioms Found.Pnp1422.clmpl_run
