/-
  lib/acc/AccGTHLin.lean — T46 shared library, P vs NP cell 5' (round 1651, MixLB route (g3), step 2): MOD_m-type
  gates over H-linear polynomials (Grolmusz–Tardos Lemma 3.11, SIAM J. Comput. 29 (2000), p. 1219, by hand).
  evP s A x is the polynomial Σ_S (Π_{q in S} x_(hs q)) * (linear form A S) over the s variables hs 0, …, hs (s-1)
  (every monomial has at most one variable outside H = {hs q}). The gate hG s h A L c0 x = h ((evP s A x +
  linF L x + c0) mod m) is, for every input, a mod-p sum of TH m s terms, each a function of the residue of one
  linear form (hlin_rep), where TH m 0 = 1 and TH m (s+1) = 2 m TH m s + 1, i.e. TH m s < (2m+1)^s. The terms,
  forms and quotient (gH, aH, KH) are explicit recursions on s; each step is AccGTDeg.deg_dec applied to the
  last H variable. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTDeg
import lib.acc.AccGTDepth
import lib.acc.AccFE4
import lib.acc.AccUnitFam

namespace LibAccGTHLin
open LibMod LibAccGTClust LibAccGTGlue LibAccGTPowZ LibAccGTLayer LibAccGTDeg
open LibAccBlkSum (blk_md blk_dv)
open LibDerange (ble_true ble_false)
open LibAccGTDepth (hdN)
open LibAccFE4 (beq_lt)
open LibAccUnitFam (blk_lt)

theorem linF_padd (a b : Nat → Nat) (x : Nat → Bool) : ∀ N,
    linF (fun n => a n + b n) x N = linF a x N + linF b x N
  | 0 => rfl
  | N + 1 => by
    show linF (fun n => a n + b n) x N + (a N + b N) * bv (x N) = linF a x N + a N * bv (x N) + (linF b x N + b N * bv (x N))
    rw [linF_padd a b x N]
    generalize linF a x N = A
    generalize linF b x N = B
    generalize bv (x N) = C
    generalize a N = D
    generalize b N = E
    lib_nat

/-- the unit form e_i scaled by j. -/
def eU (i j : Nat) : Nat → Nat := fun n => cond (Nat.beq n i) j 0

theorem linF_eU_low (i j : Nat) (x : Nat → Bool) : ∀ N, N ≤ i → linF (eU i j) x N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show linF (eU i j) x N + cond (Nat.beq N i) j 0 * bv (x N) = 0
    rw [linF_eU_low i j x N (Nat.le_of_succ_le h), beq_lt N i h]
    show 0 + 0 * bv (x N) = 0
    rw [Nat.zero_mul]

theorem linF_eU (i j : Nat) (x : Nat → Bool) : ∀ N, i < N → linF (eU i j) x N = j * bv (x i)
  | 0, h => absurd h (Nat.not_lt_zero i)
  | N + 1, h => by
    show linF (eU i j) x N + cond (Nat.beq N i) j 0 * bv (x N) = j * bv (x i)
    cases LibAccGTExp.ltCases i N with
    | inl hl =>
      have hb : Nat.beq N i = false := by
        cases hb : Nat.beq N i with
        | false => rfl
        | true => rw [Nat.eq_of_beq_eq_true hb] at hl; exact absurd hl (Nat.lt_irrefl _)
      rw [linF_eU i j x N hl, hb]
      show j * bv (x i) + 0 * bv (x N) = j * bv (x i)
      rw [Nat.zero_mul, Nat.add_zero]
    | inr hg =>
      have e : i = N := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst e
      rw [linF_eU_low i j x i (Nat.le_refl i), LibMod.beq_self i]
      show 0 + j * bv (x i) = j * bv (x i)
      rw [Nat.zero_add]

theorem sumZ_add2 (f g : Nat → Int) : ∀ M, sumZ (fun j => f j + g j) M = sumZ f M + sumZ g M
  | 0 => (show (0 : Int) = 0 + 0 by lib_int)
  | M + 1 => by
    show sumZ (fun j => f j + g j) M + (f M + g M) = sumZ f M + f M + (sumZ g M + g M)
    rw [sumZ_add2 f g M]
    generalize sumZ f M = A
    generalize sumZ g M = B
    generalize f M = C
    generalize g M = D
    lib_int

theorem arith1 (U V W c0 j M b : Nat) : U + (V + W + c0) + j * (1 + M * b) = U + V + (W + j * M * b) + (c0 + j) := by
  lib_nat

/-- the H-linear polynomial. -/
def evP (N : Nat) (hs : Nat → Nat) : Nat → (Nat → Nat → Nat) → (Nat → Bool) → Nat
  | 0, A, x => linF (A 0) x N
  | s + 1, A, x => bv (x (hs s)) * evP N hs s (fun S => A (2 * S + 1)) x + evP N hs s (fun S => A (2 * S)) x

theorem evP_padd (N : Nat) (hs : Nat → Nat) (x : Nat → Bool) : ∀ s (A B : Nat → Nat → Nat),
    evP N hs s (fun S n => A S n + B S n) x = evP N hs s A x + evP N hs s B x
  | 0, A, B => linF_padd (A 0) (B 0) x N
  | s + 1, A, B => by
    show bv (x (hs s)) * evP N hs s (fun S n => A (2 * S + 1) n + B (2 * S + 1) n) x +
        evP N hs s (fun S n => A (2 * S) n + B (2 * S) n) x =
      bv (x (hs s)) * evP N hs s (fun S => A (2 * S + 1)) x + evP N hs s (fun S => A (2 * S)) x +
        (bv (x (hs s)) * evP N hs s (fun S => B (2 * S + 1)) x + evP N hs s (fun S => B (2 * S)) x)
    rw [evP_padd N hs x s (fun S => A (2 * S + 1)) (fun S => B (2 * S + 1)),
      evP_padd N hs x s (fun S => A (2 * S)) (fun S => B (2 * S))]
    generalize bv (x (hs s)) = b
    generalize evP N hs s (fun S => A (2 * S + 1)) x = P1
    generalize evP N hs s (fun S => B (2 * S + 1)) x = P2
    generalize evP N hs s (fun S => A (2 * S)) x = P3
    generalize evP N hs s (fun S => B (2 * S)) x = P4
    lib_nat

/-- the gate. -/
def hG (m N : Nat) (hs : Nat → Nat) (s : Nat) (h : Nat → Bool) (A : Nat → Nat → Nat) (L : Nat → Nat) (c0 : Nat)
    (x : Nat → Bool) : Bool :=
  h (md m (evP N hs s A x + linF L x N + c0))

def TH (m : Nat) : Nat → Nat
  | 0 => 1
  | s + 1 => TH m s * (2 * m) + 1

def Aev (A : Nat → Nat → Nat) : Nat → Nat → Nat := fun S => A (2 * S)
def Asm (A : Nat → Nat → Nat) : Nat → Nat → Nat := fun S n => A (2 * S + 1) n + A (2 * S) n
def Lup (L : Nat → Nat) (i j : Nat) : Nat → Nat := fun n => L n + eU i j n

/-- the terms. -/
def gH (m α : Nat) (hs : Nat → Nat) : Nat → (Nat → Bool) → (Nat → Nat → Nat) → (Nat → Nat) → Nat → Nat → List Nat → Int
  | 0, h, _, _, c0 => fun _ l => ((bv (h (md m (hdN l + c0))) : Nat) : Int)
  | s + 1, h, A, L, c0 => fun i l =>
      cond (Nat.blt i (TH m s * (2 * m)))
        ((α : Int) * cond (Nat.beq (md 2 (dv (TH m s) i)) 0)
          (gH m α hs s h (Aev A) (Lup L (hs s) (dv 2 (dv (TH m s) i))) c0 (md (TH m s) i) l)
          (gH m α hs s h (Asm A) (Lup L (hs s) (dv 2 (dv (TH m s) i) * (m - 1))) (c0 + dv 2 (dv (TH m s) i))
            (md (TH m s) i) l))
        (0 - (α : Int) * cntA m h)

/-- the forms. -/
def aH (m : Nat) (hs : Nat → Nat) : Nat → (Nat → Nat → Nat) → (Nat → Nat) → Nat → Nat → Nat
  | 0, A, L => fun _ n => A 0 n + L n
  | s + 1, A, L => fun i =>
      cond (Nat.blt i (TH m s * (2 * m)))
        (cond (Nat.beq (md 2 (dv (TH m s) i)) 0)
          (aH m hs s (Aev A) (Lup L (hs s) (dv 2 (dv (TH m s) i))) (md (TH m s) i))
          (aH m hs s (Asm A) (Lup L (hs s) (dv 2 (dv (TH m s) i) * (m - 1))) (md (TH m s) i)))
        (fun _ => 0)

/-- the quotients. -/
def KH (m N α q : Nat) (hs : Nat → Nat) : Nat → (Nat → Bool) → (Nat → Nat → Nat) → (Nat → Nat) → Nat → (Nat → Bool) → Int
  | 0, _, _, _, _ => fun _ => 0
  | s + 1, h, A, L, c0 => fun x =>
      (α : Int) * sumZ (fun j => KH m N α q hs s h (Aev A) (Lup L (hs s) j) c0 x +
        KH m N α q hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j) x) m -
      ((q * bv (hG m N hs (s + 1) h A L c0 x) : Nat) : Int)

theorem resL1 (a : Nat → Nat → Nat) (m N i : Nat) (x : Nat → Bool) :
    resL a m N 1 i x 1 = [md m (linF (a i) x N)] := by
  show [md m (linF (a (i * 1 + 0)) x N)] = [md m (linF (a i) x N)]
  rw [Nat.mul_one, Nat.add_zero]

theorem sumG1 (g : Nat → List Nat → Int) (a : Nat → Nat → Nat) (m N : Nat) (x : Nat → Bool) (T : Nat) :
    sumG g a m N 1 x T = sumZ (fun i => g i [md m (linF (a i) x N)]) T := by
  rw [sumG_sumZ]
  exact sumZ_congr _ _ T (fun i _ => by rw [resL1])

/-- **H-linear gates are mod-p sums of TH m s terms over one form each.** -/
theorem hlin_rep (m N P α q : Nat) (hm : 0 < m) (hα : α * m = 1 + P * q) (hs : Nat → Nat) (hN : ∀ s, hs s < N) :
    ∀ s (h : Nat → Bool) (A : Nat → Nat → Nat) (L : Nat → Nat) (c0 : Nat) (x : Nat → Bool),
    ((bv (hG m N hs s h A L c0 x) : Nat) : Int) =
      sumG (gH m α hs s h A L c0) (aH m hs s A L) m N 1 x (TH m s) + (P : Int) * KH m N α q hs s h A L c0 x := by
  intro s
  induction s with
  | zero =>
    intro h A L c0 x
    rw [sumG1]
    show ((bv (h (md m (linF (A 0) x N + linF L x N + c0))) : Nat) : Int) =
      0 + ((bv (h (md m (hdN [md m (linF (fun n => A 0 n + L n) x N)] + c0))) : Nat) : Int) + (P : Int) * 0
    show _ = 0 + ((bv (h (md m (md m (linF (fun n => A 0 n + L n) x N) + c0))) : Nat) : Int) + (P : Int) * 0
    rw [md_add_l hm, linF_padd]
    generalize ((bv (h (md m (linF (A 0) x N + linF L x N + c0))) : Nat) : Int) = Z
    generalize (P : Int) = E
    lib_int
  | succ s ih =>
    intro h A L c0 x
    -- the degree-decreasing step on the variable hs s
    have hsplit : evP N hs (s + 1) A x + linF L x N + c0 =
        bv (x (hs s)) * evP N hs s (fun S => A (2 * S + 1)) x + (evP N hs s (Aev A) x + linF L x N + c0) := by
      show bv (x (hs s)) * evP N hs s (fun S => A (2 * S + 1)) x + evP N hs s (fun S => A (2 * S)) x + linF L x N + c0 =
        bv (x (hs s)) * evP N hs s (fun S => A (2 * S + 1)) x + (evP N hs s (fun S => A (2 * S)) x + linF L x N + c0)
      generalize bv (x (hs s)) * evP N hs s (fun S => A (2 * S + 1)) x = U
      generalize evP N hs s (fun S => A (2 * S)) x = V
      generalize linF L x N = W
      lib_nat
    have hD := deg_dec m hm P α q hα h (x (hs s)) (evP N hs s (fun S => A (2 * S + 1)) x)
      (evP N hs s (Aev A) x + linF L x N + c0)
    have hT : ((bv (hG m N hs (s + 1) h A L c0 x) : Nat) : Int) =
        ((bv (h (md m (bv (x (hs s)) * evP N hs s (fun S => A (2 * S + 1)) x +
          (evP N hs s (Aev A) x + linF L x N + c0)))) : Nat) : Int) := by
      show ((bv (h (md m (evP N hs (s + 1) A x + linF L x N + c0))) : Nat) : Int) = _
      rw [hsplit]
    -- the two families of new gates
    have hE : ∀ j, ((bv (h (md m (evP N hs s (Aev A) x + linF L x N + c0 + j * bv (x (hs s))))) : Nat) : Int) =
        ((bv (hG m N hs s h (Aev A) (Lup L (hs s) j) c0 x) : Nat) : Int) := by
      intro j
      show _ = ((bv (h (md m (evP N hs s (Aev A) x + linF (fun n => L n + eU (hs s) j n) x N + c0))) : Nat) : Int)
      rw [linF_padd, linF_eU (hs s) j x N (hN s)]
      have e : evP N hs s (Aev A) x + linF L x N + c0 + j * bv (x (hs s)) =
          evP N hs s (Aev A) x + (linF L x N + j * bv (x (hs s))) + c0 := by
        generalize evP N hs s (Aev A) x = U
        generalize linF L x N = V
        generalize j * bv (x (hs s)) = W
        lib_nat
      rw [e]
    have hO : ∀ j, ((bv (h (md m (evP N hs s (fun S => A (2 * S + 1)) x + (evP N hs s (Aev A) x + linF L x N + c0) +
          j * (1 + (m - 1) * bv (x (hs s)))))) : Nat) : Int) =
        ((bv (hG m N hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j) x) : Nat) : Int) := by
      intro j
      show _ = ((bv (h (md m (evP N hs s (fun S n => A (2 * S + 1) n + A (2 * S) n) x +
        linF (fun n => L n + eU (hs s) (j * (m - 1)) n) x N + (c0 + j)))) : Nat) : Int)
      rw [evP_padd, linF_padd, linF_eU (hs s) (j * (m - 1)) x N (hN s)]
      have e : evP N hs s (fun S => A (2 * S + 1)) x + (evP N hs s (Aev A) x + linF L x N + c0) +
          j * (1 + (m - 1) * bv (x (hs s))) =
          evP N hs s (fun S => A (2 * S + 1)) x + evP N hs s (fun S => A (2 * S)) x +
            (linF L x N + j * (m - 1) * bv (x (hs s))) + (c0 + j) := by
        show _ = evP N hs s (fun S => A (2 * S + 1)) x + evP N hs s (Aev A) x +
            (linF L x N + j * (m - 1) * bv (x (hs s))) + (c0 + j)
        generalize evP N hs s (fun S => A (2 * S + 1)) x = U
        generalize evP N hs s (Aev A) x = V
        generalize linF L x N = W
        generalize bv (x (hs s)) = b
        generalize m - 1 = M
        exact arith1 U V W c0 j M b
      rw [e]
    rw [hT, hD]
    rw [sumZ_congr _ _ m (fun j _ => hE j), sumZ_congr _ _ m (fun j _ => hO j)]
    rw [sumZ_congr _ _ m (fun j _ => ih h (Aev A) (Lup L (hs s) j) c0 x),
      sumZ_congr _ _ m (fun j _ => ih h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j) x)]
    -- the right side: split the TH (s+1) terms into 2m blocks and the constant
    rw [sumG1]
    show _ = sumZ (fun i => gH m α hs (s + 1) h A L c0 i [md m (linF (aH m hs (s + 1) A L i) x N)]) (TH m s * (2 * m)) +
        gH m α hs (s + 1) h A L c0 (TH m s * (2 * m)) [md m (linF (aH m hs (s + 1) A L (TH m s * (2 * m))) x N)] +
        (P : Int) * KH m N α q hs (s + 1) h A L c0 x
    have eLast : gH m α hs (s + 1) h A L c0 (TH m s * (2 * m)) [md m (linF (aH m hs (s + 1) A L (TH m s * (2 * m))) x N)] =
        0 - (α : Int) * cntA m h := by
      show cond (Nat.blt (TH m s * (2 * m)) (TH m s * (2 * m))) _ _ = _
      rw [show Nat.blt (TH m s * (2 * m)) (TH m s * (2 * m)) = false from ble_false _]; rfl
    rw [eLast, LibAccGTPowZ.sumZ_blocks, LibAccGTPowZ.sumZ_blocks (fun b => sumZ _ (TH m s)) 2 m]
    have eBlk : ∀ j, j < m → sumZ (fun c => sumZ (fun i' => gH m α hs (s + 1) h A L c0 (TH m s * (2 * j + c) + i')
          [md m (linF (aH m hs (s + 1) A L (TH m s * (2 * j + c) + i')) x N)]) (TH m s)) 2 =
        (α : Int) * sumG (gH m α hs s h (Aev A) (Lup L (hs s) j) c0) (aH m hs s (Aev A) (Lup L (hs s) j)) m N 1 x (TH m s) +
        (α : Int) * sumG (gH m α hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j))
          (aH m hs s (Asm A) (Lup L (hs s) (j * (m - 1)))) m N 1 x (TH m s) := by
      intro j hj
      show 0 + sumZ _ (TH m s) + sumZ _ (TH m s) = _
      rw [sumG1, sumG1, sumZ_mulL, sumZ_mulL]
      have ec : ∀ c, c < 2 → ∀ i', i' < TH m s →
          gH m α hs (s + 1) h A L c0 (TH m s * (2 * j + c) + i') [md m (linF (aH m hs (s + 1) A L (TH m s * (2 * j + c) + i')) x N)] =
          (α : Int) * cond (Nat.beq c 0)
            (gH m α hs s h (Aev A) (Lup L (hs s) j) c0 i' [md m (linF (aH m hs s (Aev A) (Lup L (hs s) j) i') x N)])
            (gH m α hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j) i'
              [md m (linF (aH m hs s (Asm A) (Lup L (hs s) (j * (m - 1))) i') x N)]) := by
        intro c hc i' hi'
        have hlt : TH m s * (2 * j + c) + i' < TH m s * (2 * m) := blk_lt (TH m s) (2 * j + c) i' (2 * m) (blk_lt 2 j c m hj hc) hi'
        have hblt : Nat.blt (TH m s * (2 * j + c) + i') (TH m s * (2 * m)) = true := ble_true _ _ hlt
        have hd : dv (TH m s) (TH m s * (2 * j + c) + i') = 2 * j + c := blk_dv (TH m s) (2 * j + c) i' hi'
        have hmd : md (TH m s) (TH m s * (2 * j + c) + i') = i' := blk_md (TH m s) (2 * j + c) i' hi'
        show cond (Nat.blt (TH m s * (2 * j + c) + i') (TH m s * (2 * m))) _ _ = _
        rw [hblt]
        show (α : Int) * cond (Nat.beq (md 2 (dv (TH m s) (TH m s * (2 * j + c) + i'))) 0) _ _ = _
        have ea : aH m hs (s + 1) A L (TH m s * (2 * j + c) + i') =
            cond (Nat.beq c 0) (aH m hs s (Aev A) (Lup L (hs s) j) i') (aH m hs s (Asm A) (Lup L (hs s) (j * (m - 1))) i') := by
          show cond (Nat.blt (TH m s * (2 * j + c) + i') (TH m s * (2 * m))) _ _ = _
          rw [hblt]
          show cond (Nat.beq (md 2 (dv (TH m s) (TH m s * (2 * j + c) + i'))) 0) _ _ = _
          rw [hd, hmd, blk_md 2 j c hc, blk_dv 2 j c hc]
        rw [ea, hd, hmd, blk_md 2 j c hc, blk_dv 2 j c hc]
        cases c with
        | zero => rfl
        | succ c' =>
          have : c' = 0 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hc)) (Nat.zero_le _)
          subst this
          rfl
      rw [sumZ_congr _ _ _ (fun i' hi' => ec 0 (Nat.zero_lt_succ 1) i' hi'),
        sumZ_congr _ _ _ (fun i' hi' => ec 1 (Nat.lt_succ_self 1) i' hi')]
      show 0 + sumZ (fun i' => (α : Int) * gH m α hs s h (Aev A) (Lup L (hs s) j) c0 i' _) (TH m s) +
        sumZ (fun i' => (α : Int) * gH m α hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j) i' _) (TH m s) = _
      generalize sumZ (fun i' => (α : Int) * gH m α hs s h (Aev A) (Lup L (hs s) j) c0 i'
        [md m (linF (aH m hs s (Aev A) (Lup L (hs s) j) i') x N)]) (TH m s) = U
      generalize sumZ (fun i' => (α : Int) * gH m α hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j) i'
        [md m (linF (aH m hs s (Asm A) (Lup L (hs s) (j * (m - 1))) i') x N)]) (TH m s) = V
      lib_int
    rw [sumZ_congr _ _ m eBlk]
    show _ = sumZ _ m + (0 - (α : Int) * cntA m h) + (P : Int) * ((α : Int) * sumZ (fun j =>
        KH m N α q hs s h (Aev A) (Lup L (hs s) j) c0 x +
        KH m N α q hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j) x) m -
      ((q * bv (hG m N hs (s + 1) h A L c0 x) : Nat) : Int))
    have hq : ((q * bv (h (md m (bv (x (hs s)) * evP N hs s (fun S => A (2 * S + 1)) x +
        (evP N hs s (Aev A) x + linF L x N + c0)))) : Nat) : Int) =
        ((q * bv (hG m N hs (s + 1) h A L c0 x) : Nat) : Int) := by
      show _ = ((q * bv (h (md m (evP N hs (s + 1) A x + linF L x N + c0))) : Nat) : Int)
      rw [hsplit]
    rw [hq]
    rw [show sumZ (fun j => (α : Int) * sumG (gH m α hs s h (Aev A) (Lup L (hs s) j) c0) (aH m hs s (Aev A) (Lup L (hs s) j)) m N 1 x (TH m s) +
        (α : Int) * sumG (gH m α hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j))
          (aH m hs s (Asm A) (Lup L (hs s) (j * (m - 1)))) m N 1 x (TH m s)) m =
      (α : Int) * sumZ (fun j => sumG (gH m α hs s h (Aev A) (Lup L (hs s) j) c0) (aH m hs s (Aev A) (Lup L (hs s) j)) m N 1 x (TH m s)) m +
      (α : Int) * sumZ (fun j => sumG (gH m α hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j))
          (aH m hs s (Asm A) (Lup L (hs s) (j * (m - 1)))) m N 1 x (TH m s)) m by
      rw [sumZ_mulL, sumZ_mulL, ← sumZ_add2]]
    rw [show sumZ (fun j => sumG (gH m α hs s h (Aev A) (Lup L (hs s) j) c0) (aH m hs s (Aev A) (Lup L (hs s) j)) m N 1 x (TH m s) +
          (P : Int) * KH m N α q hs s h (Aev A) (Lup L (hs s) j) c0 x) m =
        sumZ (fun j => sumG (gH m α hs s h (Aev A) (Lup L (hs s) j) c0) (aH m hs s (Aev A) (Lup L (hs s) j)) m N 1 x (TH m s)) m +
          (P : Int) * sumZ (fun j => KH m N α q hs s h (Aev A) (Lup L (hs s) j) c0 x) m from sumZ_lin _ _ _ m,
      show sumZ (fun j => sumG (gH m α hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j))
          (aH m hs s (Asm A) (Lup L (hs s) (j * (m - 1)))) m N 1 x (TH m s) +
          (P : Int) * KH m N α q hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j) x) m =
        sumZ (fun j => sumG (gH m α hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j))
          (aH m hs s (Asm A) (Lup L (hs s) (j * (m - 1)))) m N 1 x (TH m s)) m +
          (P : Int) * sumZ (fun j => KH m N α q hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j) x) m from sumZ_lin _ _ _ m]
    rw [show sumZ (fun j => KH m N α q hs s h (Aev A) (Lup L (hs s) j) c0 x +
        KH m N α q hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j) x) m =
      sumZ (fun j => KH m N α q hs s h (Aev A) (Lup L (hs s) j) c0 x) m +
        sumZ (fun j => KH m N α q hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j) x) m from sumZ_add2 _ _ m]
    generalize sumZ (fun j => sumG (gH m α hs s h (Aev A) (Lup L (hs s) j) c0) (aH m hs s (Aev A) (Lup L (hs s) j)) m N 1 x (TH m s)) m = S1
    generalize sumZ (fun j => sumG (gH m α hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j))
      (aH m hs s (Asm A) (Lup L (hs s) (j * (m - 1)))) m N 1 x (TH m s)) m = S2
    generalize sumZ (fun j => KH m N α q hs s h (Aev A) (Lup L (hs s) j) c0 x) m = K1
    generalize sumZ (fun j => KH m N α q hs s h (Asm A) (Lup L (hs s) (j * (m - 1))) (c0 + j) x) m = K2
    generalize ((q * bv (hG m N hs (s + 1) h A L c0 x) : Nat) : Int) = Q
    generalize (α : Int) = a
    generalize (P : Int) = E
    generalize cntA m h = C
    lib_int

end LibAccGTHLin

#print axioms LibAccGTHLin.linF_padd
#print axioms LibAccGTHLin.linF_eU_low
#print axioms LibAccGTHLin.linF_eU
#print axioms LibAccGTHLin.sumZ_add2
#print axioms LibAccGTHLin.arith1
#print axioms LibAccGTHLin.evP_padd
#print axioms LibAccGTHLin.resL1
#print axioms LibAccGTHLin.sumG1
#print axioms LibAccGTHLin.hlin_rep
