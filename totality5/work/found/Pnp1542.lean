/-
  T330 piece 1542. found/Pnp1542 -- the skeleton entry check of one register (route (a)-2, PNP_MAP
  note 91 progress 175, step (c2-c)): SkRegAt is SkAAt (Pnp1539), SkBAt (Pnp1540) and SkCAt (Pnp1541)
  in a row on the base R. skreg_run: from the node number p in R + 6 the run either rejects or reaches
  e with binV (zB s ++ hi1) + |decC own| = binV (low2 ++ hi2) + 2^s and binV lb2 = 2^s, where hi1 is the
  high chunk of the cell of p, own its own slot, and low2, hi2, lb2 the chunks of the cell of the node
  of value binV p + 1; every register is then as at the start (the work registers R + 1 .. R + 4,
  R + 7, R + 8, R + 13 .. R + 22 empty again, the supplies and the node kept).

  SkRegAt; skreg_run.
    * SkRegAt; skreg_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1541

namespace Found.Pnp1542

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1179 (pw)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1325 (nb)
open Found.Pnp1302 (addL)
open Found.Pnp1352 (zB)
open Found.Pnp1338 (decC)
open Found.Pnp1539 (SkAAt ska_run fr23)
open Found.Pnp1540 (SkBAt skb_run)
open Found.Pnp1541 (SkCAt skc_run)

/-- The skeleton entry check of one register. -/
structure SkRegAt (q : List IIns) (o k R a1 e1 a2 e2 a3 o1 o2 o3 o4 o5 o6 m6 o7 a7 o8 eA : Nat)
    (b1 b2 c1 f1 c2 f2 c3 b3 b4 d4 b5 d5 b6 b7 eB : Nat) (g1 g2 g3 g4 g5 m5 e Nn : Nat)
    (ps0 ps1 ps2 ps3 : List Bool) : Prop where
  sa : SkAAt q o k R a1 e1 a2 e2 a3 o1 o2 o3 o4 o5 o6 m6 o7 a7 o8 eA ps0 ps1 ps2 ps3
  sb : SkBAt q eA k R b1 b2 c1 f1 c2 f2 c3 b3 b4 d4 b5 d5 b6 b7 eB ps0 ps1 ps2
  sc : SkCAt q eB k R g1 g2 g3 g4 g5 m5 e Nn

theorem skreg_run (xs : List (List Bool)) (q : List IIns) (o k R a1 e1 a2 e2 a3 o1 o2 o3 o4 o5 o6 m6 o7 a7 o8 eA : Nat)
    (b1 b2 c1 f1 c2 f2 c3 b3 b4 d4 b5 d5 b6 b7 eB : Nat) (g1 g2 g3 g4 g5 m5 e Nn : Nat) (ps0 ps1 ps2 ps3 : List Bool)
    (he : SkRegAt q o k R a1 e1 a2 e2 a3 o1 o2 o3 o4 o5 o6 m6 o7 a7 o8 eA b1 b2 c1 f1 c2 f2 c3 b3 b4 d4 b5 d5 b6 b7 eB
      g1 g2 g3 g4 g5 m5 e Nn ps0 ps1 ps2 ps3)
    (s W : Nat) (p : List Bool) (x : Nat -> List Bool)
    (x1 : x (R + 1) = []) (x2 : x (R + 2) = []) (x3 : x (R + 3) = []) (x4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h12 : x (R + 12) = onesL s) (h6 : x (R + 6) = p) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h13 : x (R + 13) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = [])
    (h16 : x (R + 16) = []) (h17 : x (R + 17) = []) (h18 : x (R + 18) = []) (h19 : x (R + 19) = [])
    (h20 : x (R + 20) = []) (h21 : x (R + 21) = []) (h22 : x (R + 22) = []) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x e y /\
        binV (zB s ++ rdL xs k (binV (rA ps1 p)) W []) + (decC (rdL xs k (binV (rA ps3 p)) W [])).length =
          binV (rdL xs k (binV (rA ps0 (addL false p (true :: [])))) s [] ++
            rdL xs k (binV (rA ps1 (addL false p (true :: [])))) W []) + pw 2 s /\
        binV (rdL xs k (binV (rA ps2 (addL false p (true :: [])))) W []) = pw 2 s /\
        y (R + 1) = [] /\ y (R + 2) = [] /\ y (R + 3) = [] /\ y (R + 4) = [] /\ y (R + 5) = onesL W /\
        y (R + 6) = p /\ y (R + 7) = [] /\ y (R + 8) = [] /\ y (R + 12) = onesL s /\
        y (R + 13) = [] /\ y (R + 14) = [] /\ y (R + 15) = [] /\ y (R + 16) = [] /\ y (R + 17) = [] /\
        y (R + 18) = [] /\ y (R + 19) = [] /\ y (R + 20) = [] /\ y (R + 21) = [] /\ y (R + 22) = [] /\
        y (R + 9) = x (R + 9) /\ y (R + 10) = x (R + 10) /\ y (R + 11) = x (R + 11) /\
        (forall i, i < R \/ R + 23 <= i -> y i = x i)) \/
      IRuns xs q N o x Nn y := by
  obtain ⟨NA, yA, RA, vA, a1', a2', a3', a4', a7', a8', a13, a14, a15, a19, a20, a22, a5, a12, a6, a9, a10, a11,
    a17, a18, a21, kA⟩ := ska_run xs q o k R a1 e1 a2 e2 a3 o1 o2 o3 o4 o5 o6 m6 o7 a7 o8 eA ps0 ps1 ps2 ps3 he.sa
    s W p x x1 x2 x3 x4 h5 h12 h6 h7 h8 h13 h14 h15 h16 h19 h20 h22
  obtain ⟨NB, yB, RB, vB, b15, b21, b6, bb1, bb2, bb3, bb4, bb7, bb8, b13, b14, b18, b19, b20, b22, b5', b12, b16,
    b9, b10, b11, kB⟩ := skb_run xs q eA k R b1 b2 c1 f1 c2 f2 c3 b3 b4 d4 b5 d5 b6 b7 eB ps0 ps1 ps2 he.sb s W p yA
    a1' a2' a3' a4' a5 a12 a6 a7' a8' a13 a14 a15 (a17.trans h17) (a18.trans h18) a19 a20 (a21.trans h21) a22
  obtain ⟨NC, y, OC⟩ := skc_run xs q eB k R g1 g2 g3 g4 g5 m5 e Nn he.sc s _ _ _ p yB (b16.trans rfl) rfl rfl b21 b12
    b18 b20 b22
  cases OC with
  | inr RC => exact ⟨_, y, Or.inr (iruns_seq xs q _ NC _ _ _ _ _ _ (iruns_seq xs q NA NB _ _ _ _ _ _ RA RB) RC)⟩
  | inl OC =>
    obtain ⟨RC, eq1, eq2, c6, c15, c16, c17, c18, c20, c21, c22, c12, kC⟩ := OC
    have KC : forall c, Nat.beq c 6 = false -> Nat.beq c 15 = false -> Nat.beq c 16 = false -> Nat.beq c 17 = false ->
        Nat.beq c 18 = false -> Nat.beq c 20 = false -> Nat.beq c 21 = false -> Nat.beq c 22 = false ->
        Nat.beq c 12 = false -> y (R + c) = yB (R + c) :=
      fun c a b d f g h i j l => kC _ (nb R c 6 a) (nb R c 15 b) (nb R c 16 d) (nb R c 17 f) (nb R c 18 g) (nb R c 20 h)
        (nb R c 21 i) (nb R c 22 j) (nb R c 12 l)
    refine ⟨_, y, Or.inl ⟨iruns_seq xs q _ NC _ _ _ _ _ _ (iruns_seq xs q NA NB _ _ _ _ _ _ RA RB) RC, ?_, ?_,
      (KC 1 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans bb1, (KC 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans bb2,
      (KC 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans bb3, (KC 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans bb4,
      (KC 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans b5', c6,
      (KC 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans bb7, (KC 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans bb8, c12,
      (KC 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans b13, (KC 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans b14,
      c15, c16, c17, c18, (KC 19 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans b19, c20, c21, c22,
      (KC 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (b9.trans a9),
      (KC 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (b10.trans a10),
      (KC 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (b11.trans a11), ?_⟩⟩
    · rw [<- vA, <- vB]; exact eq1
    · rw [<- b15]; exact eq2
    · intro i hi
      rw [kC i (fr23 R i 6 rfl hi) (fr23 R i 15 rfl hi) (fr23 R i 16 rfl hi) (fr23 R i 17 rfl hi) (fr23 R i 18 rfl hi)
        (fr23 R i 20 rfl hi) (fr23 R i 21 rfl hi) (fr23 R i 22 rfl hi) (fr23 R i 12 rfl hi), kB i hi, kA i hi]

end Found.Pnp1542

#print axioms Found.Pnp1542.skreg_run
