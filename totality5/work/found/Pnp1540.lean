/-
  T330 piece 1540. found/Pnp1540 -- the next cell for the skeleton entry check (route (a)-2,
  PNP_MAP note 91 progress 173, step (c2-c)): SkBAt keeps the node number p of R + 6 in R + 21, adds
  one to R + 6 (one pushed bit and the adder AddAtB of Pnp1302), reads the cell of the next node
  (OwnAt, Pnp1418: low2, hi2, lb2 on R + 13, R + 14, R + 15), moves hi2 and then low2 onto R + 17 (so
  R + 17 holds low2 ++ hi2), makes 2^s on R + 18 (Pow2At, Pnp1536, from a copy of the s supply) and adds
  it to R + 17. skb_run: binV (R + 17) = binV (low2 ++ hi2) + 2^s for the cell at the node of value
  binV p + 1, R + 15 holds lb2, R + 21 holds p, the work registers are empty again, the supplies and
  R + 16 are kept, and every register below R or from R + 23 on is kept, as are R + 9 .. R + 11.

  SkBAt; skb_run.
    * SkBAt; skb_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1539
import found.Pnp1536

namespace Found.Pnp1540

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp801 (irun1_push)
open Found.Pnp1179 (pw)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA CopyAt copy_run app_nil2)
open Found.Pnp1325 (nb)
open Found.Pnp1302 (addL AddAtB add_run binV_addL)
open Found.Pnp1420 (MvcAt mvc_run)
open Found.Pnp1418 (OwnAt own_run)
open Found.Pnp1536 (Pow2At pow2_run)
open Found.Pnp1539 (fr23)

/-- The next cell for the skeleton entry check. -/
structure SkBAt (q : List IIns) (o k R o1 o2 a1 e1 a2 e2 a3 o3 o4 b4 o5 b5 o6 o7 e : Nat)
    (ps0 ps1 ps2 : List Bool) : Prop where
  cp : CopyAt q o (R + 6) (R + 21) (R + 20) o1
  pu : inthI q o1 = some (.base (.push (R + 19) true))
  ad : AddAtB q (o1 + 1) (R + 6) (R + 19) (R + 20) o2
  ow : OwnAt q o2 k R a1 e1 a2 e2 a3 o3 ps0 ps1 ps2
  m1 : MvcAt q o3 (R + 14) (R + 17) (R + 20) o4 b4
  m2 : MvcAt q o4 (R + 13) (R + 17) (R + 20) o5 b5
  cs : CopyAt q o5 (R + 12) (R + 22) (R + 20) o6
  pw : Pow2At q o6 (R + 22) (R + 18) o7
  a2 : AddAtB q o7 (R + 17) (R + 18) (R + 20) e

theorem skb_run (xs : List (List Bool)) (q : List IIns) (o k R o1 o2 a1 e1 a2 e2 a3 o3 o4 b4 o5 b5 o6 o7 e : Nat)
    (ps0 ps1 ps2 : List Bool) (he : SkBAt q o k R o1 o2 a1 e1 a2 e2 a3 o3 o4 b4 o5 b5 o6 o7 e ps0 ps1 ps2)
    (s W : Nat) (p : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h12 : x (R + 12) = onesL s) (h6 : x (R + 6) = p) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h13 : x (R + 13) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = [])
    (h17 : x (R + 17) = []) (h18 : x (R + 18) = []) (h19 : x (R + 19) = []) (h20 : x (R + 20) = [])
    (h21 : x (R + 21) = []) (h22 : x (R + 22) = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x e y /\
      binV (y (R + 17)) = binV (rdL xs k (binV (rA ps0 (addL false p (true :: [])))) s [] ++
        rdL xs k (binV (rA ps1 (addL false p (true :: [])))) W []) + pw 2 s /\
      y (R + 15) = rdL xs k (binV (rA ps2 (addL false p (true :: [])))) W [] /\
      y (R + 21) = p /\ y (R + 6) = addL false p (true :: []) /\
      y (R + 1) = [] /\ y (R + 2) = [] /\ y (R + 3) = [] /\ y (R + 4) = [] /\ y (R + 7) = [] /\ y (R + 8) = [] /\
      y (R + 13) = [] /\ y (R + 14) = [] /\ y (R + 18) = [] /\ y (R + 19) = [] /\ y (R + 20) = [] /\ y (R + 22) = [] /\
      y (R + 5) = onesL W /\ y (R + 12) = onesL s /\ y (R + 16) = x (R + 16) /\
      y (R + 9) = x (R + 9) /\ y (R + 10) = x (R + 10) /\ y (R + 11) = x (R + 11) /\
      (forall i, i < R \/ R + 23 <= i -> y i = x i) := by
  -- 1. keep the node number in R + 21
  obtain ⟨N1, y1, _, R1, c6, c21, c20, k1⟩ := copy_run xs q o (R + 6) (R + 21) (R + 20) o1 he.cp
    (nb R 6 20 rfl) (nb R 21 20 rfl) (nb R 6 21 rfl) (nb R 21 6 rfl) (nb R 20 6 rfl) p [] x h6 h21 h20
  rw [app_nil2] at c21
  have K1 : forall c, Nat.beq c 6 = false -> Nat.beq c 21 = false -> Nat.beq c 20 = false -> y1 (R + c) = x (R + c) :=
    fun c a b d => k1 _ (nb R c 6 a) (nb R c 21 b) (nb R c 20 d)
  -- 2. one bit, 3. add it to the node number
  have R2 := irun1_push xs q o1 (R + 19) true he.pu y1
  have u19 : upd y1 (R + 19) (true :: y1 (R + 19)) (R + 19) = true :: [] := by
    rw [upd_same, K1 19 rfl rfl rfl, h19]
  have U2 : forall c, Nat.beq c 19 = false -> upd y1 (R + 19) (true :: y1 (R + 19)) (R + c) = y1 (R + c) :=
    fun c a => upd_other _ _ _ _ (nb R c 19 a)
  obtain ⟨N3, y3, _, R3, a6, a19, a20, k3⟩ := add_run xs q (o1 + 1) (R + 6) (R + 19) (R + 20) o2 he.ad
    (nb R 6 19 rfl) (nb R 19 6 rfl) (nb R 6 20 rfl) (nb R 20 6 rfl) (nb R 19 20 rfl) (nb R 20 19 rfl) p (true :: [])
    _ ((U2 6 rfl).trans c6) u19 ((U2 20 rfl).trans c20)
  have K3 : forall c, Nat.beq c 6 = false -> Nat.beq c 19 = false -> Nat.beq c 20 = false -> y3 (R + c) = y1 (R + c) :=
    fun c a b d => (k3 _ (nb R c 6 a) (nb R c 19 b) (nb R c 20 d)).trans (U2 c b)
  have K13 : forall c, Nat.beq c 6 = false -> Nat.beq c 19 = false -> Nat.beq c 20 = false -> Nat.beq c 21 = false ->
      y3 (R + c) = x (R + c) := fun c a b d f => (K3 c a b d).trans (K1 c a f d)
  -- 4. the cell of the next node
  obtain ⟨N4, y4, _, R4, d13, d14, d15, s5, s12, j6, z1, z2, z3, z4, z7, z8, kc4, ko4⟩ :=
    own_run xs q o2 k R a1 e1 a2 e2 a3 o3 ps0 ps1 ps2 he.ow s W _ y3
    ((K13 1 rfl rfl rfl rfl).trans g1) ((K13 2 rfl rfl rfl rfl).trans g2) ((K13 3 rfl rfl rfl rfl).trans g3)
    ((K13 4 rfl rfl rfl rfl).trans g4) ((K13 5 rfl rfl rfl rfl).trans h5) ((K13 12 rfl rfl rfl rfl).trans h12) a6
    ((K13 7 rfl rfl rfl rfl).trans h7) ((K13 8 rfl rfl rfl rfl).trans h8) ((K13 13 rfl rfl rfl rfl).trans h13)
    ((K13 14 rfl rfl rfl rfl).trans h14) ((K13 15 rfl rfl rfl rfl).trans h15)
  have K4 : forall c, Nat.ble 16 c = true -> y4 (R + c) = y3 (R + c) := fun c hc =>
    ko4 (R + c) (Or.inr (Nat.add_le_add_left (Nat.le_of_ble_eq_true hc) R))
  -- 5, 6. hi2 and then low2 onto R + 17
  obtain ⟨N5, y5, _, R5, m14, m17, m20, k5⟩ := mvc_run xs q o3 (R + 14) (R + 17) (R + 20) o4 b4 he.m1
    (nb R 14 20 rfl) (nb R 17 20 rfl) (nb R 14 17 rfl) _ [] y4 d14 ((K4 17 rfl).trans ((K13 17 rfl rfl rfl rfl).trans h17))
    ((K4 20 rfl).trans a20)
  rw [app_nil2] at m17
  have K5 : forall c, Nat.beq c 14 = false -> Nat.beq c 17 = false -> Nat.beq c 20 = false -> y5 (R + c) = y4 (R + c) :=
    fun c a b d => k5 _ (nb R c 14 a) (nb R c 17 b) (nb R c 20 d)
  obtain ⟨N6, y6, _, R6, n13, n17, n20, k6⟩ := mvc_run xs q o4 (R + 13) (R + 17) (R + 20) o5 b5 he.m2
    (nb R 13 20 rfl) (nb R 17 20 rfl) (nb R 13 17 rfl) _ _ y5 ((K5 13 rfl rfl rfl).trans d13) m17 m20
  have K6 : forall c, Nat.beq c 13 = false -> Nat.beq c 17 = false -> Nat.beq c 20 = false -> y6 (R + c) = y5 (R + c) :=
    fun c a b d => k6 _ (nb R c 13 a) (nb R c 17 b) (nb R c 20 d)
  -- 7. a copy of the s supply, 8. 2^s on R + 18
  obtain ⟨N7, y7, _, R7, t12, t22, t20, k7⟩ := copy_run xs q o5 (R + 12) (R + 22) (R + 20) o6 he.cs
    (nb R 12 20 rfl) (nb R 22 20 rfl) (nb R 12 22 rfl) (nb R 22 12 rfl) (nb R 20 12 rfl) (onesL s) []
    y6 ((K6 12 rfl rfl rfl).trans ((K5 12 rfl rfl rfl).trans s12))
    ((K6 22 rfl rfl rfl).trans ((K5 22 rfl rfl rfl).trans ((K4 22 rfl).trans ((K13 22 rfl rfl rfl rfl).trans h22)))) n20
  rw [app_nil2] at t22
  have K7 : forall c, Nat.beq c 12 = false -> Nat.beq c 22 = false -> Nat.beq c 20 = false -> y7 (R + c) = y6 (R + c) :=
    fun c a b d => k7 _ (nb R c 12 a) (nb R c 22 b) (nb R c 20 d)
  obtain ⟨N8, y8, R8, p18, v18, p22, k8⟩ := pow2_run xs q o6 (R + 22) (R + 18) o7 he.pw (nb R 22 18 rfl) (nb R 18 22 rfl)
    _ y7 t22 ((K7 18 rfl rfl rfl).trans ((K6 18 rfl rfl rfl).trans ((K5 18 rfl rfl rfl).trans ((K4 18 rfl).trans
      ((K13 18 rfl rfl rfl rfl).trans h18)))))
  have K8 : forall c, Nat.beq c 22 = false -> Nat.beq c 18 = false -> y8 (R + c) = y7 (R + c) :=
    fun c a b => k8 _ (nb R c 22 a) (nb R c 18 b)
  -- 9. add 2^s to R + 17
  obtain ⟨N9, y, _, R9, f17, f18, f20, k9⟩ := add_run xs q o7 (R + 17) (R + 18) (R + 20) e he.a2
    (nb R 17 18 rfl) (nb R 18 17 rfl) (nb R 17 20 rfl) (nb R 20 17 rfl) (nb R 18 20 rfl) (nb R 20 18 rfl) _ _
    y8 ((K8 17 rfl rfl).trans ((K7 17 rfl rfl rfl).trans n17)) p18 ((K8 20 rfl rfl).trans t20)
  have K9 : forall c, Nat.beq c 17 = false -> Nat.beq c 18 = false -> Nat.beq c 20 = false -> y (R + c) = y8 (R + c) :=
    fun c a b d => k9 _ (nb R c 17 a) (nb R c 18 b) (nb R c 20 d)
  have KB : forall c, Nat.beq c 17 = false -> Nat.beq c 18 = false -> Nat.beq c 20 = false -> Nat.beq c 22 = false ->
      Nat.beq c 12 = false -> Nat.beq c 13 = false -> Nat.beq c 14 = false -> y (R + c) = y4 (R + c) :=
    fun c a b d f g h i => (K9 c a b d).trans ((K8 c f b).trans ((K7 c g f d).trans ((K6 c h a d).trans (K5 c i a d))))
  have len_s : (onesL s).length = s := Found.Pnp1326.len_ones1 s
  refine ⟨_, y, iruns_seq xs q _ N9 _ _ _ _ _ _ (iruns_seq xs q _ N8 _ _ _ _ _ _ (iruns_seq xs q _ N7 _ _ _ _ _ _
    (iruns_seq xs q _ N6 _ _ _ _ _ _ (iruns_seq xs q _ N5 _ _ _ _ _ _ (iruns_seq xs q _ N4 _ _ _ _ _ _
    (iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q N1 1 _ _ _ _ _ _ R1 R2) R3) R4) R5) R6) R7) R8) R9,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f17, binV_addL, len_s, Found.Pnp1536.pow_val]; rfl
  · exact (KB 15 rfl rfl rfl rfl rfl rfl rfl).trans d15
  · exact (KB 21 rfl rfl rfl rfl rfl rfl rfl).trans ((K4 21 rfl).trans ((K3 21 rfl rfl rfl).trans c21))
  · exact (KB 6 rfl rfl rfl rfl rfl rfl rfl).trans j6
  · exact (KB 1 rfl rfl rfl rfl rfl rfl rfl).trans z1
  · exact (KB 2 rfl rfl rfl rfl rfl rfl rfl).trans z2
  · exact (KB 3 rfl rfl rfl rfl rfl rfl rfl).trans z3
  · exact (KB 4 rfl rfl rfl rfl rfl rfl rfl).trans z4
  · exact (KB 7 rfl rfl rfl rfl rfl rfl rfl).trans z7
  · exact (KB 8 rfl rfl rfl rfl rfl rfl rfl).trans z8
  · exact (K9 13 rfl rfl rfl).trans ((K8 13 rfl rfl).trans ((K7 13 rfl rfl rfl).trans n13))
  · exact (K9 14 rfl rfl rfl).trans ((K8 14 rfl rfl).trans ((K7 14 rfl rfl rfl).trans ((K6 14 rfl rfl rfl).trans m14)))
  · exact f18
  · exact (K9 19 rfl rfl rfl).trans ((K8 19 rfl rfl).trans ((K7 19 rfl rfl rfl).trans ((K6 19 rfl rfl rfl).trans
      ((K5 19 rfl rfl rfl).trans ((K4 19 rfl).trans a19)))))
  · exact f20
  · exact (K9 22 rfl rfl rfl).trans p22
  · exact (KB 5 rfl rfl rfl rfl rfl rfl rfl).trans s5
  · exact (K9 12 rfl rfl rfl).trans ((K8 12 rfl rfl).trans t12)
  · exact (KB 16 rfl rfl rfl rfl rfl rfl rfl).trans ((K4 16 rfl).trans (K13 16 rfl rfl rfl rfl))
  · exact (KB 9 rfl rfl rfl rfl rfl rfl rfl).trans ((kc4 9 rfl rfl).trans (K13 9 rfl rfl rfl rfl))
  · exact (KB 10 rfl rfl rfl rfl rfl rfl rfl).trans ((kc4 10 rfl rfl).trans (K13 10 rfl rfl rfl rfl))
  · exact (KB 11 rfl rfl rfl rfl rfl rfl rfl).trans ((kc4 11 rfl rfl).trans (K13 11 rfl rfl rfl rfl))
  · intro i hi
    have hi16 : i < R \/ R + 16 <= i := by
      cases hi with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 16 <= 23) R) h)
    rw [k9 i (fr23 R i 17 rfl hi) (fr23 R i 18 rfl hi) (fr23 R i 20 rfl hi),
      k8 i (fr23 R i 22 rfl hi) (fr23 R i 18 rfl hi),
      k7 i (fr23 R i 12 rfl hi) (fr23 R i 22 rfl hi) (fr23 R i 20 rfl hi),
      k6 i (fr23 R i 13 rfl hi) (fr23 R i 17 rfl hi) (fr23 R i 20 rfl hi),
      k5 i (fr23 R i 14 rfl hi) (fr23 R i 17 rfl hi) (fr23 R i 20 rfl hi), ko4 i hi16,
      k3 i (fr23 R i 6 rfl hi) (fr23 R i 19 rfl hi) (fr23 R i 20 rfl hi), upd_other _ _ _ _ (fr23 R i 19 rfl hi),
      k1 i (fr23 R i 6 rfl hi) (fr23 R i 21 rfl hi) (fr23 R i 20 rfl hi)]

end Found.Pnp1540

#print axioms Found.Pnp1540.skb_run
