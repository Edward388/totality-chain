/-
  lib/acc/AccXm3Par.lean — T46 shared library, P vs NP cell 5' (round 1176, ladder X5 of W66xm3).
  Parity-bottom model: s parity gates with masks Ss, output (w . x) xor a_(c mod 3), c = number of gates on.
  The gate count is congruent mod 3 to an expansion gl in 2s characters (chi S = 2 - 2 eps S mod 3, cm_gl); a function
  of c mod 3 is a polynomial of degree 2 (Lagrange over F_3, lag), so the output is congruent mod 3 to an expansion
  expA of length 1 + 2s + 4s^2 (products of expansions via mulL, evL_mulL).
    xm3_par: if such a circuit computes the second count bit b2 on all inputs of even length n, then
      2^n <= 4 s^2 + 2 s + 3 (with AccB2Aff.aff_walsh3 and AccSpars.spars_bound).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSpars
namespace LibAccXm3Par
open LibAccFpDeg LibAccWalsh3 LibAccB2Walsh LibAccB2Aff LibAccSpars

theorem len_app : ∀ (A B : List (List Bool × Int)), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add B.length).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app A B, Nat.add_right_comm]

theorem evL_app (x : List Bool) : ∀ (A B : List (List Bool × Int)), evL (A ++ B) x = evL A x + evL B x
  | [], B => by show evL B x = 0 + evL B x; generalize evL B x = z; lib_int
  | (T, c) :: A, B => by
    show c * eps T x + evL (A ++ B) x = c * eps T x + evL A x + evL B x
    rw [evL_app x A B]; generalize c * eps T x = p; generalize evL A x = q; generalize evL B x = r; lib_int

theorem ok_app (n : Nat) : ∀ (A B : List (List Bool × Int)), lenOK n A → lenOK n B → lenOK n (A ++ B)
  | [], _, _, hB => hB
  | (_, _) :: A, B, hA, hB => ⟨hA.1, ok_app n A B hA.2 hB⟩

/-- Scale every coefficient. -/
def sc (a : Int) : List (List Bool × Int) → List (List Bool × Int)
  | [] => []
  | (T, c) :: L => (T, a * c) :: sc a L

theorem evL_sc (a : Int) (x : List Bool) : ∀ L, evL (sc a L) x = a * evL L x
  | [] => by show (0 : Int) = a * 0; lib_int
  | (T, c) :: L => by
    show a * c * eps T x + evL (sc a L) x = a * (c * eps T x + evL L x)
    rw [evL_sc a x L]; generalize eps T x = e; generalize evL L x = z; lib_int

theorem len_sc (a : Int) : ∀ L, (sc a L).length = L.length
  | [] => rfl
  | (_, _) :: L => by show (sc a L).length + 1 = L.length + 1; rw [len_sc a L]

theorem ok_sc (n : Nat) (a : Int) : ∀ L, lenOK n L → lenOK n (sc a L)
  | [], h => h
  | (_, _) :: L, h => ⟨h.1, ok_sc n a L h.2⟩

/-- Multiply one entry into a list. -/
def scl (T : List Bool) (c : Int) : List (List Bool × Int) → List (List Bool × Int)
  | [] => []
  | (T', c') :: M => (lx T T', c * c') :: scl T c M

def mulL : List (List Bool × Int) → List (List Bool × Int) → List (List Bool × Int)
  | [], _ => []
  | (T, c) :: L, M => scl T c M ++ mulL L M

theorem evL_scl (n : Nat) (T : List Bool) (hT : T.length = n) (c : Int) (x : List Bool) :
    ∀ M, lenOK n M → evL (scl T c M) x = c * eps T x * evL M x
  | [], _ => by show (0 : Int) = c * eps T x * 0; lib_int
  | (T', c') :: M, hM => by
    show c * c' * eps (lx T T') x + evL (scl T c M) x = c * eps T x * (c' * eps T' x + evL M x)
    rw [evL_scl n T hT c x M hM.2, ← eps_mul T T' x (by rw [hT, hM.1])]
    generalize eps T x = a; generalize eps T' x = b; generalize evL M x = z; lib_int

theorem evL_mulL (n : Nat) (x : List Bool) : ∀ L M, lenOK n L → lenOK n M → evL (mulL L M) x = evL L x * evL M x
  | [], M, _, _ => by show (0 : Int) = 0 * evL M x; lib_int
  | (T, c) :: L, M, hL, hM => by
    show evL (scl T c M ++ mulL L M) x = (c * eps T x + evL L x) * evL M x
    rw [evL_app, evL_scl n T hL.1 c x M hM, evL_mulL n x L M hL.2 hM]
    generalize eps T x = a; generalize evL L x = b; generalize evL M x = z; lib_int

theorem len_scl (T : List Bool) (c : Int) : ∀ M, (scl T c M).length = M.length
  | [] => rfl
  | (_, _) :: M => by show (scl T c M).length + 1 = M.length + 1; rw [len_scl T c M]

theorem len_mulL : ∀ L M, (mulL L M).length = L.length * M.length
  | [], M => (Nat.zero_mul M.length).symm
  | (T, c) :: L, M => by
    show (scl T c M ++ mulL L M).length = (L.length + 1) * M.length
    rw [len_app, len_scl, len_mulL L M, Nat.succ_mul, Nat.add_comm]

theorem ok_scl (n : Nat) (T : List Bool) (hT : T.length = n) (c : Int) : ∀ M, lenOK n M → lenOK n (scl T c M)
  | [], h => h
  | (T', _) :: M, h => ⟨by rw [len_lx T T' (by rw [hT, h.1]), hT], ok_scl n T hT c M h.2⟩

theorem ok_mulL (n : Nat) : ∀ L M, lenOK n L → lenOK n M → lenOK n (mulL L M)
  | [], _, _, _ => trivial
  | (T, c) :: L, M, hL, hM => ok_app n _ _ (ok_scl n T hL.1 c M hM) (ok_mulL n L M hL.2 hM)

/-- Parity gates: number of masks S with S . x odd. -/
def cntOn : List (List Bool) → List Bool → Nat
  | [], _ => 0
  | S :: Ss, x => cond (ip S x) (cntOn Ss x + 1) (cntOn Ss x)

def allLen (n : Nat) : List (List Bool) → Prop
  | [] => True
  | S :: Ss => S.length = n ∧ allLen n Ss

/-- Expansion of the gate count mod 3: chi S = 2 - 2 eps S (mod 3). -/
def gl (n : Nat) : List (List Bool) → List (List Bool × Int)
  | [] => []
  | S :: Ss => (zeros n, 2) :: (S, -2) :: gl n Ss

theorem len_gl (n : Nat) : ∀ Ss : List (List Bool), (gl n Ss).length = 2 * Ss.length
  | [] => rfl
  | _ :: Ss => by
    show (gl n Ss).length + 1 + 1 = 2 * (Ss.length + 1)
    rw [len_gl n Ss]; generalize Ss.length = k; lib_nat

theorem ok_gl (n : Nat) : ∀ Ss, allLen n Ss → lenOK n (gl n Ss)
  | [], _ => trivial
  | _ :: Ss, h => ⟨len_zeros n, h.1, ok_gl n Ss h.2⟩

theorem cm_gl (n : Nat) (x : List Bool) : ∀ Ss, CongM 3 (Int.ofNat (cntOn Ss x)) (evL (gl n Ss) x)
  | [] => cm_refl 3 0
  | S :: Ss => by
    have ih := cm_gl n x Ss
    have hz : eps (zeros n) x = 1 := eps_zeros n x
    have h2 := two_chi S x
    have e : evL (gl n (S :: Ss)) x = 2 * eps (zeros n) x + (-2 * eps S x + evL (gl n Ss) x) := rfl
    rw [e, hz]
    have hc : CongM 3 (chi S x) (2 * 1 + -2 * eps S x) := ⟨-(chi S x), by
      calc chi S x - (2 * 1 + -2 * eps S x) = chi S x - 2 + 2 * eps S x := by lib_int
        _ = chi S x - 2 + (2 - 2 * (2 * chi S x)) := by rw [show 2 * eps S x = 2 - 2 * (2 * chi S x) by rw [h2]; lib_int]
        _ = 3 * -(chi S x) := by lib_int⟩
    have e2 : Int.ofNat (cntOn (S :: Ss) x) = chi S x + Int.ofNat (cntOn Ss x) := by
      show Int.ofNat (cond (ip S x) (cntOn Ss x + 1) (cntOn Ss x)) = cond (ip S x) 1 0 + Int.ofNat (cntOn Ss x)
      cases ip S x
      · show Int.ofNat (cntOn Ss x) = 0 + Int.ofNat (cntOn Ss x); generalize Int.ofNat (cntOn Ss x) = z; lib_int
      · show Int.ofNat (cntOn Ss x) + 1 = 1 + Int.ofNat (cntOn Ss x); generalize Int.ofNat (cntOn Ss x) = z; lib_int
    rw [e2]
    have := cm_add hc ih
    have e3 : 2 * 1 + -2 * eps S x + evL (gl n Ss) x = 2 * 1 + (-2 * eps S x + evL (gl n Ss) x) := by
      generalize eps S x = a; generalize evL (gl n Ss) x = b; lib_int
    rw [e3] at this
    exact this

/-- A function of the count mod 3 with values A0, A1, A2. -/
def triI (A0 A1 A2 : Int) : Nat → Int
  | 0 => A0
  | 1 => A1
  | 2 => A2
  | k + 3 => triI A0 A1 A2 k

def poly3 (A0 A1 A2 t : Int) : Int := A0 + (2 * A1 + A2) * t + (-A0 + 2 * A1 + 2 * A2) * (t * t)

theorem lag : ∀ (A0 A1 A2 : Int) (k : Nat), CongM 3 (triI A0 A1 A2 k) (poly3 A0 A1 A2 (Int.ofNat k))
  | A0, A1, A2, 0 => ⟨0, by show A0 - (A0 + (2 * A1 + A2) * 0 + (-A0 + 2 * A1 + 2 * A2) * (0 * 0)) = 3 * 0; lib_int⟩
  | A0, A1, A2, 1 => ⟨-(A1 + A2), by
      show A1 - (A0 + (2 * A1 + A2) * 1 + (-A0 + 2 * A1 + 2 * A2) * (1 * 1)) = 3 * -(A1 + A2); lib_int⟩
  | A0, A1, A2, 2 => ⟨A0 - 4 * A1 - 3 * A2, by
      show A2 - (A0 + (2 * A1 + A2) * 2 + (-A0 + 2 * A1 + 2 * A2) * (2 * 2)) = 3 * (A0 - 4 * A1 - 3 * A2); lib_int⟩
  | A0, A1, A2, k + 3 => by
    have ih := lag A0 A1 A2 k
    have e : Int.ofNat (k + 3) = Int.ofNat k + 3 := rfl
    show CongM 3 (triI A0 A1 A2 k) (poly3 A0 A1 A2 (Int.ofNat (k + 3)))
    rw [e]
    refine cm_trans ih ⟨-((2 * A1 + A2) + (-A0 + 2 * A1 + 2 * A2) * (2 * Int.ofNat k + 3)), ?_⟩
    unfold poly3
    generalize Int.ofNat k = t
    lib_int

theorem cm_poly3 (A0 A1 A2 : Int) {t t' : Int} (h : CongM 3 t t') : CongM 3 (poly3 A0 A1 A2 t) (poly3 A0 A1 A2 t') :=
  cm_add (cm_add (cm_refl 3 A0) (cm_mul (cm_refl 3 _) h)) (cm_mul (cm_refl 3 _) (cm_mul h h))

/-- The full expansion of A(count). -/
def expA (n : Nat) (A0 A1 A2 : Int) (Ss : List (List Bool)) : List (List Bool × Int) :=
  (zeros n, A0) :: (sc (2 * A1 + A2) (gl n Ss) ++ sc (-A0 + 2 * A1 + 2 * A2) (mulL (gl n Ss) (gl n Ss)))

theorem evL_expA (n : Nat) (A0 A1 A2 : Int) (Ss : List (List Bool)) (h : allLen n Ss) (x : List Bool) :
    evL (expA n A0 A1 A2 Ss) x = poly3 A0 A1 A2 (evL (gl n Ss) x) := by
  show A0 * eps (zeros n) x + evL (sc (2 * A1 + A2) (gl n Ss) ++ sc (-A0 + 2 * A1 + 2 * A2) (mulL (gl n Ss) (gl n Ss))) x = _
  rw [eps_zeros, evL_app, evL_sc, evL_sc, evL_mulL n x _ _ (ok_gl n Ss h) (ok_gl n Ss h)]
  unfold poly3
  generalize evL (gl n Ss) x = v
  lib_int

theorem len_expA (n : Nat) (A0 A1 A2 : Int) (Ss : List (List Bool)) :
    (expA n A0 A1 A2 Ss).length = 1 + 2 * Ss.length + 2 * Ss.length * (2 * Ss.length) := by
  show (sc (2 * A1 + A2) (gl n Ss) ++ sc (-A0 + 2 * A1 + 2 * A2) (mulL (gl n Ss) (gl n Ss))).length + 1 = _
  rw [len_app, len_sc, len_sc, len_mulL, len_gl]
  generalize 2 * Ss.length = k
  lib_nat

theorem ok_expA (n : Nat) (A0 A1 A2 : Int) (Ss : List (List Bool)) (h : allLen n Ss) : lenOK n (expA n A0 A1 A2 Ss) :=
  ⟨len_zeros n, ok_app n _ _ (ok_sc n _ _ (ok_gl n Ss h)) (ok_sc n _ _ (ok_mulL n _ _ (ok_gl n Ss h) (ok_gl n Ss h)))⟩

/-- Values of the 0/1 top: tri a0 a1 a2 k = a_(k mod 3). -/
def triB (a0 a1 a2 : Bool) : Nat → Bool
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | k + 3 => triB a0 a1 a2 k

def bI (b : Bool) : Int := cond b 1 0

theorem triB_I (a0 a1 a2 : Bool) : ∀ k, bI (triB a0 a1 a2 k) = triI (bI a0) (bI a1) (bI a2) k
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => triB_I a0 a1 a2 k

theorem get4_01 : ∀ k : Nat, get4 base k = 0 ∨ get4 base k = 1
  | 0 => Or.inl rfl
  | 1 => Or.inl rfl
  | 2 => Or.inr rfl
  | 3 => Or.inr rfl
  | k + 4 => get4_01 k


theorem fin_case (p t : Bool) (b : Int) (h01 : b = 0 ∨ b = 1) (e : bI (xor p t) = b) :
    CongM 3 (b + cond p 1 0 - 2 * b * cond p 1 0) (bI t) := by
  cases h01 with
  | inl h =>
    subst h
    cases p <;> cases t
    · exact ⟨0, by decide⟩
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact ⟨0, by decide⟩
  | inr h =>
    subst h
    cases p <;> cases t
    · exact absurd e (by decide)
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact absurd e (by decide)

/-- **W66xm3 parity-bottom bound.** s parity gates with masks Ss, output = (w . x) xor a_(count mod 3). If this
    computes the second count bit b2 on all inputs of even length n, then 2^n <= 4 s^2 + 2 s + 3. -/
theorem xm3_par (n : Nat) (hn : par n = false) (Ss : List (List Bool)) (hS : allLen n Ss) (w : List Bool)
    (hw : w.length = n) (a0 a1 a2 : Bool)
    (hc : ∀ x, x.length = n → bI (xor (ip w x) (triB a0 a1 a2 (cntOn Ss x))) = get4 base (cntB x)) :
    2 ^ n ≤ 1 + 2 * Ss.length + 2 * Ss.length * (2 * Ss.length) + 2 := by
  rw [← len_expA n (bI a0) (bI a1) (bI a2) Ss]
  refine spars_bound n (fT w) (expA n (bI a0) (bI a1) (bI a2) Ss) (ok_expA n _ _ _ Ss hS) ?_ (zeros n) w (len_zeros n) hw
    (fun m hm h1 h2 => aff_walsh3 n hn m w hm hw h1 h2)
  intro x hx
  rw [evL_expA n _ _ _ Ss hS x]
  refine cm_trans ?_ (cm_poly3 _ _ _ (cm_gl n x Ss))
  refine cm_trans ?_ (lag _ _ _ (cntOn Ss x))
  rw [← triB_I]
  have e := hc x hx
  have h01 := get4_01 (cntB x)
  rw [← e] at h01
  unfold fT chi
  rw [← e]
  exact fin_case (ip w x) _ _ h01 rfl

end LibAccXm3Par

#print axioms LibAccXm3Par.xm3_par
#print axioms LibAccXm3Par.lag
#print axioms LibAccXm3Par.cm_gl
#print axioms LibAccXm3Par.evL_expA
#print axioms LibAccXm3Par.len_expA
#print axioms LibAccXm3Par.ok_expA
#print axioms LibAccXm3Par.evL_mulL
#print axioms LibAccXm3Par.len_mulL
#print axioms LibAccXm3Par.ok_mulL
#print axioms LibAccXm3Par.evL_scl
#print axioms LibAccXm3Par.len_scl
#print axioms LibAccXm3Par.ok_scl
#print axioms LibAccXm3Par.evL_sc
#print axioms LibAccXm3Par.len_sc
#print axioms LibAccXm3Par.ok_sc
#print axioms LibAccXm3Par.evL_app
#print axioms LibAccXm3Par.len_app
#print axioms LibAccXm3Par.ok_app
#print axioms LibAccXm3Par.len_gl
#print axioms LibAccXm3Par.ok_gl
#print axioms LibAccXm3Par.cm_poly3
#print axioms LibAccXm3Par.triB_I
#print axioms LibAccXm3Par.get4_01
#print axioms LibAccXm3Par.fin_case
