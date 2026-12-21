/-
  T330 piece 2172. found/Pnp2172 -- the instruction lists of the J test and of the predecessor test (route
  (a)-2, concrete checker H10 step (v), part (E6) F6d). JTestAtL is the J test (JTestAt, Pnp2134); the
  comparison of its first step exits to o + 37, so the free slot o + 36 holds a jump to o + 37. PrAtL is the
  predecessor test (PrAt, Pnp2139): a comparison, the head test, and K pairs of cell tests (CellAtL,
  Pnp2171) one after another. cp0 r is where the cell pair of row r starts and aF r e the label of cell
  (r, e), with aF K 0 the given last exit. jtest_of_code and pr_of_code give the layouts from a program.

  JTestAtL, jtest_of_code, cp0, cpos, isZ, aF, aF_lt, CellsS, cells_len, cells_at, PrAtL, pr_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2171
import found.Pnp2170

namespace Found.Pnp2172

set_option autoImplicit false

open Found.Pnp774 (IIns inthI)
open Found.Pnp1921 (CodeAt copyL copy_of_code)
open Found.Pnp1929 (code_app code_cons code_eq)
open Found.Pnp2164 (LtCpAtL LtCpAtL_len LtCpAt_of_code Clr3AtL Clr3AtL_len Clr3At_of_code)
open Found.Pnp2171 (JLoopAtL JLoopAtL_len JLoopAt_of_code HdAtL HdAtL_len HdAt_of_code CellAtL CellAtL_len CellAt_of_code)
open Found.Pnp2170 (copyL_len)

def JTestAtL (o k Sw G D X Cc Z Pt Nj Yes No : Nat) : List IIns :=
  LtCpAtL o Z X (G + 1) (G + 4) (G + 2) (o + 37) No ++ (.base (.jmp (o + 37)) ::
    (copyL (o + 37) Pt (G + 3) (G + 2) (o + 49) ++ (copyL (o + 49) Nj Cc (G + 2) (o + 61) ++
    (JLoopAtL (o + 61) k Sw G D X Cc (o + 160) (o + 163) ++ (Clr3AtL (o + 160) D Cc (G + 3) Yes ++ Clr3AtL (o + 163) D Cc (G + 3) No)))))

theorem jtest_len (o k Sw G D X Cc Z Pt Nj Yes No : Nat) : (JTestAtL o k Sw G D X Cc Z Pt Nj Yes No).length = 166 := by
  unfold JTestAtL
  rw [Found.Pnp668.len_app, LtCpAtL_len, Found.Pnp2168.len_cons, Found.Pnp668.len_app, copyL_len, Found.Pnp668.len_app, copyL_len,
    Found.Pnp668.len_app, JLoopAtL_len, Found.Pnp668.len_app, Clr3AtL_len, Clr3AtL_len]

theorem jtest_of_code (q : List IIns) (o k Sw G D X Cc Z Pt Nj Yes No : Nat) (h : CodeAt q o (JTestAtL o k Sw G D X Cc Z Pt Nj Yes No)) :
    Found.Pnp2134.JTestAt q o k Sw G D X Cc Z Pt Nj (o + 61 + 98) (o + 61 + 62) (o + 160) (o + 163) (o + 160 + 1) (o + 160 + 2)
      (o + 163 + 1) (o + 163 + 2) Yes No := by
  obtain ⟨c1, r1⟩ := code_app q _ _ _ h
  rw [LtCpAtL_len] at r1
  obtain ⟨_, r2⟩ := code_cons q _ _ _ r1
  obtain ⟨c3, r3⟩ := code_app q _ _ _ (code_eq q _ (o + 37) _ rfl r2)
  rw [copyL_len] at r3
  obtain ⟨c4, r4⟩ := code_app q _ _ _ (code_eq q _ (o + 49) _ rfl r3)
  rw [copyL_len] at r4
  obtain ⟨c5, r5⟩ := code_app q _ _ _ (code_eq q _ (o + 61) _ rfl r4)
  rw [JLoopAtL_len] at r5
  obtain ⟨c6, c7⟩ := code_app q _ _ _ (code_eq q _ (o + 160) _ rfl r5)
  rw [Clr3AtL_len] at c7
  exact ⟨LtCpAt_of_code q o Z X (G + 1) (G + 4) (G + 2) (o + 37) No c1, copy_of_code q _ Pt (G + 3) (G + 2) _ c3,
    copy_of_code q _ Nj Cc (G + 2) _ c4, JLoopAt_of_code q _ k Sw G D X Cc _ _ c5, Clr3At_of_code q _ D Cc (G + 3) Yes c6,
    Clr3At_of_code q _ D Cc (G + 3) No (code_eq q _ (o + 163) _ rfl c7)⟩

/-- Where the cell pair of row r starts. -/
def cp0 (o : Nat) (Wps : Nat -> List Bool) : Nat -> Nat
  | 0 => o + 129
  | r + 1 => cp0 o Wps r + ((Wps (2 * r + 0)).length + 248) + ((Wps (2 * r + 1)).length + 248)

def cpos (o : Nat) (Wps : Nat -> List Bool) : Nat -> Nat -> Nat
  | r, 0 => cp0 o Wps r
  | r, _ + 1 => cp0 o Wps r + ((Wps (2 * r + 0)).length + 248)

def isZ : Nat -> Bool
  | 0 => true
  | _ + 1 => false

/-- The label of cell (r, e); cell (K, 0) is the last exit No. -/
def aF (o K No : Nat) (Wps : Nat -> List Bool) (r e : Nat) : Nat :=
  cond (Nat.beq r K && isZ e) No (cpos o Wps r e)

theorem aF_lt (o K No : Nat) (Wps : Nat -> List Bool) (r e : Nat) (h : r < K) : aF o K No Wps r e = cpos o Wps r e := by
  unfold aF
  rw [Found.Pnp1305.nb_lt r K h]
  rfl

theorem aF_K (o K No : Nat) (Wps : Nat -> List Bool) : aF o K No Wps K 0 = No := by
  unfold aF
  rw [Found.Pnp2148.beq_self K]
  rfl

def cellP (o K k S G V Xr D P T Yes No : Nat) (Wps : Nat -> List Bool) (r : Nat) : List IIns :=
  CellAtL (cp0 o Wps r) k S G V Xr D P T Yes (aF o K No Wps r 1) (Wps (2 * r + 0)) ++
    CellAtL (cpos o Wps r 1) k S G V Xr D P T Yes (aF o K No Wps (r + 1) 0) (Wps (2 * r + 1))

def CellsS (o K k S G V Xr D P T Yes No : Nat) (Wps : Nat -> List Bool) : Nat -> List IIns
  | 0 => []
  | n + 1 => CellsS o K k S G V Xr D P T Yes No Wps n ++ cellP o K k S G V Xr D P T Yes No Wps n

theorem cells_len (o K k S G V Xr D P T Yes No : Nat) (Wps : Nat -> List Bool) : forall n,
    cp0 o Wps 0 + (CellsS o K k S G V Xr D P T Yes No Wps n).length = cp0 o Wps n
  | 0 => rfl
  | n + 1 => by
    show cp0 o Wps 0 + (CellsS o K k S G V Xr D P T Yes No Wps n ++ cellP o K k S G V Xr D P T Yes No Wps n).length =
      cp0 o Wps n + ((Wps (2 * n + 0)).length + 248) + ((Wps (2 * n + 1)).length + 248)
    unfold cellP
    rw [Found.Pnp668.len_app, <- Nat.add_assoc, cells_len o K k S G V Xr D P T Yes No Wps n, Found.Pnp668.len_app,
      CellAtL_len, CellAtL_len, <- Nat.add_assoc]

theorem cells_at (q : List IIns) (o K k S G V Xr D P T Yes No : Nat) (Wps : Nat -> List Bool) : forall n,
    CodeAt q (cp0 o Wps 0) (CellsS o K k S G V Xr D P T Yes No Wps n) ->
    forall r, r < n -> CodeAt q (cp0 o Wps r) (cellP o K k S G V Xr D P T Yes No Wps r)
  | 0, _, r, hr => absurd hr (Nat.not_lt_zero r)
  | n + 1, h, r, hr => by
    obtain ⟨c1, c2⟩ := code_app q _ _ _ h
    rw [cells_len] at c2
    cases Found.Pnp2092.lt_or_ge' r n with
    | inl l => exact cells_at q o K k S G V Xr D P T Yes No Wps n c1 r l
    | inr g =>
      have e : r = n := Nat.le_antisymm (Nat.le_of_lt_succ hr) g
      rw [e]
      exact c2

def PrAtL (o k S G V Xr D P T Z K Yes No : Nat) (Wps : Nat -> List Bool) : List IIns :=
  LtCpAtL o Z V (G + 1) (G + 4) (G + 2) (o + 36) No ++ (HdAtL (o + 36) G V Xr T Yes (aF o K No Wps 0 0) ++
    CellsS o K k S G V Xr D P T Yes No Wps K)

theorem pr_of_code (q : List IIns) (o k S G V Xr D P T Z K Yes No : Nat) (Wps : Nat -> List Bool)
    (h : CodeAt q o (PrAtL o k S G V Xr D P T Z K Yes No Wps)) :
    Found.Pnp2139.PrAt q o k S G V Xr D P T Z (o + 36) (o + 36 + 55) (o + 36 + 91) (o + 36 + 92) K Yes No (aF o K No Wps) Wps := by
  obtain ⟨c1, r1⟩ := code_app q _ _ _ h
  rw [LtCpAtL_len] at r1
  obtain ⟨c2, r2⟩ := code_app q _ _ _ r1
  rw [HdAtL_len] at r2
  have r3 : CodeAt q (cp0 o Wps 0) (CellsS o K k S G V Xr D P T Yes No Wps K) := code_eq q _ _ _ rfl r2
  have cl := cells_at q o K k S G V Xr D P T Yes No Wps K r3
  refine ⟨LtCpAt_of_code q o Z V (G + 1) (G + 4) (G + 2) (o + 36) No c1, HdAt_of_code q _ G V Xr T Yes _ c2,
    fun r hr => ?_, fun r hr => ?_, aF_K o K No Wps⟩
  · obtain ⟨a0, _⟩ := code_app q _ _ _ (cl r hr)
    rw [aF_lt o K No Wps r 0 hr]
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, CellAt_of_code q _ k S G V Xr D P T Yes _ _ a0⟩
  · obtain ⟨_, a1⟩ := code_app q _ _ _ (cl r hr)
    rw [CellAtL_len] at a1
    rw [aF_lt o K No Wps r 1 hr]
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, CellAt_of_code q _ k S G V Xr D P T Yes _ _ a1⟩

end Found.Pnp2172

#print axioms Found.Pnp2172.JTestAtL
#print axioms Found.Pnp2172.jtest_len
#print axioms Found.Pnp2172.jtest_of_code
#print axioms Found.Pnp2172.cp0
#print axioms Found.Pnp2172.cpos
#print axioms Found.Pnp2172.isZ
#print axioms Found.Pnp2172.aF
#print axioms Found.Pnp2172.aF_lt
#print axioms Found.Pnp2172.aF_K
#print axioms Found.Pnp2172.cellP
#print axioms Found.Pnp2172.CellsS
#print axioms Found.Pnp2172.cells_len
#print axioms Found.Pnp2172.cells_at
#print axioms Found.Pnp2172.PrAtL
#print axioms Found.Pnp2172.pr_of_code
