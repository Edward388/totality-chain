/-
  stmt/clay/HaarGM — T45C-c4, stage 1: the S^3 moments of the T45 statement as normalised Gaussian moments, and the
  passage from the polynomials of stmt/clay/GaugeGrp (MP, variable lists) to the term lists of ym/GaussPoly
  (exponent lists of length 4).
    ms_gm      momS3 e0 e1 e2 e3 = GM [e0, e1, e2, e3] · wq (e0 + e1 + e2 + e3),  wq s = 1 / denF (s / 2)
               (GM = product of the Gaussian moments (e_i − 1)!!, zero as soon as some e_i is odd)
    conv_mul   conv (p · q) = mulP (conv p) (conv q)
    momP_WL    momP F = WL (conv F) = Σ c · GM(e) · wq(|e|)
  Lean 4 core only, no axioms.
-/
import stmt.clay.HaarSU2
import stmt.clay.AltFact
import ym.GaussPoly
import lib.Semi

namespace Open.YangMillsC.HaarGM

open LibRat Open.YangMills Open.YangMillsC LibRing Open.YangMillsC.AltFact Gauss GaussPoly

theorem two_mul' : ∀ h : Nat, 2 * h = h + h := by intro h; lib_nat

/-- parity of e, with the matching Gaussian moment -/
theorem par : ∀ e : Nat, (evenB e = true ∧ gm e = oddF (halfN e) ∧ e = halfN e + halfN e) ∨ (evenB e = false ∧ gm e = 0)
  | 0 => Or.inl ⟨rfl, rfl, rfl⟩
  | 1 => Or.inr ⟨rfl, rfl⟩
  | e + 2 => by
    rcases par e with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1, ?_, ?_⟩
      · show (e + 1) * gm e = (2 * halfN e + 1) * oddF (halfN e)
        rw [h2, two_mul', ← h3]
      · show e + 2 = (halfN e + 1) + (halfN e + 1)
        calc e + 2 = (halfN e + halfN e) + 2 := by rw [← h3]
          _ = (halfN e + 1) + (halfN e + 1) := by lib_nat
    · exact Or.inr ⟨h1, by show (e + 1) * gm e = 0; rw [h2]; rfl⟩

def wq (s : Nat) : Q := invQ (qN (denF (halfN s)))

theorem half_dbl : ∀ a : Nat, halfN (a + a) = a
  | 0 => rfl
  | a + 1 => by
    show halfN (a + 1 + (a + 1)) = a + 1
    rw [show a + 1 + (a + 1) = (a + a) + 2 by lib_nat]
    show halfN (a + a) + 1 = a + 1
    rw [half_dbl a]

theorem qN_zero' : qN 0 = ratR.zero := rfl

/-- **the S^3 moments are normalised Gaussian moments** -/
theorem ms_gm (e0 e1 e2 e3 : Nat) :
    momS3 e0 e1 e2 e3 = mulQ (qN (GM [e0, e1, e2, e3])) (wq (e0 + (e1 + (e2 + (e3 + 0))))) := by
  unfold momS3
  rcases par e0 with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
  · rcases par e1 with ⟨b1, b2, b3⟩ | ⟨b1, b2⟩
    · rcases par e2 with ⟨c1, c2, c3⟩ | ⟨c1, c2⟩
      · rcases par e3 with ⟨d1, d2, d3⟩ | ⟨d1, d2⟩
        · rw [a1, b1, c1, d1]
          show qdiv _ _ = _
          have hs : e0 + (e1 + (e2 + (e3 + 0))) = (halfN e0 + halfN e1 + halfN e2 + halfN e3) + (halfN e0 + halfN e1 + halfN e2 + halfN e3) := by
            calc e0 + (e1 + (e2 + (e3 + 0))) = (halfN e0 + halfN e0) + ((halfN e1 + halfN e1) + ((halfN e2 + halfN e2) + ((halfN e3 + halfN e3) + 0))) := by
                  rw [← a3, ← b3, ← c3, ← d3]
              _ = _ := by lib_nat
          show ratR.mul (qN (oddF (halfN e0) * oddF (halfN e1) * oddF (halfN e2) * oddF (halfN e3)))
              (invQ (qN (denF (halfN e0 + halfN e1 + halfN e2 + halfN e3)))) =
            ratR.mul (qN (gm e0 * (gm e1 * (gm e2 * (gm e3 * 1))))) (invQ (qN (denF (halfN (e0 + (e1 + (e2 + (e3 + 0))))))))
          rw [hs, half_dbl, a2, b2, c2, d2, qN_mul, qN_mul, qN_mul, qN_mul, qN_mul, qN_mul, qN_mul]
          show _ = ratR.mul (ratR.mul (qN (oddF (halfN e0))) (ratR.mul (qN (oddF (halfN e1))) (ratR.mul (qN (oddF (halfN e2)))
            (ratR.mul (qN (oddF (halfN e3))) (qN 1))))) _
          rw [show qN 1 = ratR.one from rfl]
          lib_ring
        · rw [a1, b1, c1, d1]
          show zeroQ = ratR.mul (qN (gm e0 * (gm e1 * (gm e2 * (gm e3 * 1))))) _
          rw [d2]
          show ratR.zero = ratR.mul (qN (gm e0 * (gm e1 * (gm e2 * 0)))) _
          rw [show gm e0 * (gm e1 * (gm e2 * 0)) = 0 by lib_nat, qN_zero']; lib_ring
      · rw [a1, b1, c1]
        show zeroQ = ratR.mul (qN (gm e0 * (gm e1 * (gm e2 * (gm e3 * 1))))) _
        rw [c2]
        show ratR.zero = ratR.mul (qN (gm e0 * (gm e1 * (0 * (gm e3 * 1))))) _
        rw [show gm e0 * (gm e1 * (0 * (gm e3 * 1))) = 0 by lib_nat, qN_zero']; lib_ring
    · rw [a1, b1]
      show zeroQ = ratR.mul (qN (gm e0 * (gm e1 * (gm e2 * (gm e3 * 1))))) _
      rw [b2]
      show ratR.zero = ratR.mul (qN (gm e0 * (0 * (gm e2 * (gm e3 * 1))))) _
      rw [show gm e0 * (0 * (gm e2 * (gm e3 * 1))) = 0 by lib_nat, qN_zero']; lib_ring
  · rw [a1]
    show zeroQ = ratR.mul (qN (gm e0 * (gm e1 * (gm e2 * (gm e3 * 1))))) _
    rw [a2]
    show ratR.zero = ratR.mul (qN (0 * (gm e1 * (gm e2 * (gm e3 * 1))))) _
    rw [show 0 * (gm e1 * (gm e2 * (gm e3 * 1))) = 0 by lib_nat, qN_zero']; lib_ring

/-! ## from MP to Gaussian term lists -/

def ex (m : List Nat) : List Nat := [cntN 0 m, cntN 1 m, cntN 2 m, cntN 3 m]

def conv : MP → List (Term Q)
  | [] => []
  | (c, m) :: r => (c, ex m) :: conv r

theorem zadd : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zadd n)

theorem nassoc (a b : Nat) : ∀ c : Nat, a + (b + c) = a + b + c
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (nassoc a b c)

theorem cnt_app (k : Nat) : ∀ (m n : List Nat), cntN k (m ++ n) = cntN k m + cntN k n
  | [], n => (zadd _).symm
  | v :: m, n => by
    show cond (Nat.beq v k) 1 0 + cntN k (m ++ n) = (cond (Nat.beq v k) 1 0 + cntN k m) + cntN k n
    rw [cnt_app k m n, nassoc]

theorem ex_app (m n : List Nat) : ex (m ++ n) = addE (ex m) (ex n) := by
  show [cntN 0 (m ++ n), cntN 1 (m ++ n), cntN 2 (m ++ n), cntN 3 (m ++ n)] =
    [cntN 0 m + cntN 0 n, cntN 1 m + cntN 1 n, cntN 2 m + cntN 2 n, cntN 3 m + cntN 3 n]
  rw [cnt_app, cnt_app, cnt_app, cnt_app]

theorem conv_app : ∀ (p q : MP), conv (p ++ q) = conv p ++ conv q
  | [], _ => rfl
  | (c, m) :: r, q => by
    show (c, ex m) :: conv (r ++ q) = (c, ex m) :: (conv r ++ conv q)
    rw [conv_app r q]

theorem conv_scale (c : Q) (m : List Nat) : ∀ B : MP, conv (mpScale c m B) = (conv B).map (mulT ratR (c, ex m))
  | [] => rfl
  | (d, n) :: r => by
    show (mulQ c d, ex (m ++ n)) :: conv (mpScale c m r) = (ratR.mul c d, addE (ex m) (ex n)) :: (conv r).map (mulT ratR (c, ex m))
    rw [ex_app, conv_scale c m r] <;> rfl

/-- **conversion respects products** -/
theorem conv_mul (B : MP) : ∀ A : MP, conv (mpMul A B) = mulP ratR (conv A) (conv B)
  | [] => rfl
  | (c, m) :: r => by
    show conv (mpScale c m B ++ mpMul r B) = (conv B).map (mulT ratR (c, ex m)) ++ mulP ratR (conv r) (conv B)
    rw [conv_app, conv_scale, conv_mul B r]

theorem len_conv : ∀ F : MP, LenP 4 (conv F)
  | [] => trivial
  | (_, _) :: r => ⟨rfl, len_conv r⟩

/-- the normalised Gaussian functional on term lists -/
def WL : List (Term Q) → Q
  | [] => zeroQ
  | t :: r => addQ (mulQ t.1 (mulQ (qN (GM t.2)) (wq (sumL t.2)))) (WL r)

/-- **momP is the normalised Gaussian functional** -/
theorem momP_WL : ∀ F : MP, momP F = WL (conv F)
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (momS3 (cntN 0 m) (cntN 1 m) (cntN 2 m) (cntN 3 m))) (momP r) =
      addQ (mulQ c (mulQ (qN (GM (ex m))) (wq (sumL (ex m))))) (WL (conv r))
    rw [ms_gm, momP_WL r] <;> rfl

end Open.YangMillsC.HaarGM

#print axioms Open.YangMillsC.HaarGM.two_mul'
#print axioms Open.YangMillsC.HaarGM.par
#print axioms Open.YangMillsC.HaarGM.half_dbl
#print axioms Open.YangMillsC.HaarGM.qN_zero'
#print axioms Open.YangMillsC.HaarGM.ms_gm
#print axioms Open.YangMillsC.HaarGM.zadd
#print axioms Open.YangMillsC.HaarGM.nassoc
#print axioms Open.YangMillsC.HaarGM.cnt_app
#print axioms Open.YangMillsC.HaarGM.ex_app
#print axioms Open.YangMillsC.HaarGM.conv_app
#print axioms Open.YangMillsC.HaarGM.conv_scale
#print axioms Open.YangMillsC.HaarGM.conv_mul
#print axioms Open.YangMillsC.HaarGM.len_conv
#print axioms Open.YangMillsC.HaarGM.momP_WL
