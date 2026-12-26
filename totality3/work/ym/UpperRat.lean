/-
  ym/UpperRat — T45, MK-start: the row law of the cut heat list at a rational base, in every ordered field and with no extra hypothesis.
  ym/VLrClose.lr_upper_all5 (every 0 < Q < 1, every row n, every cut L) assumes that a = 0 or a ≠ 0 is decided for every a of the
  field, and that the field is Archimedean.  Both hold for the rationals.  For Q = a/b the inequality, multiplied by a power of b, is
  an inequality between natural numbers; it is read off in the rationals and cast into the field:
    up_cast     b^(2E+F) times each side of the row law is the cast of one natural number, in every field with Q b = a
    nat_law     the inequality between these natural numbers, for 1 ≤ a < b
    upper_rat   **LRat (C(hH Q, L)) K_Q n for every ordered field, every Q with Q b = a, 1 ≤ a < b, every n and every L**
  Lean 4 core only, no axioms.
-/
import ym.VLrClose
import ym.AutoRun
import ym.WilsonZdE
import ym.BoxConv
import lib.NatSub
import ym.HeatLadder
import ym.UVRec
import ym.HaarGenE
import ym.IntBox
import ym.HaarGenS
import lib.RatArch

namespace UpperRat

open YMChain LinkIntegral SU2Char

def sN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sN f n + f n

/-- the exponent of the list -/
def ex (j : Nat) : Nat := j * (j + 2) + j * (j + 2)
/-- numerators of the list, common denominator b^(ex L) -/
def hN (a b L j : Nat) : Nat := (j + 1) * (a ^ ex j * b ^ (ex L - ex j))
/-- the product coefficient -/
def pN (a b L n : Nat) : Nat := sN (fun j => sN (fun k => Fusion.cg j k n * (hN a b L j * hN a b L k)) L) L
/-- numerators of the reference -/
def kN (a b E m : Nat) : Nat := (m + 1) * (a ^ (m * (m + 2)) * b ^ (E - m * (m + 2)))

theorem ex_mono (j L : Nat) (h : j < L) : ex j ≤ ex L :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.le_of_lt h) (Nat.add_le_add_right (Nat.le_of_lt h) 2))
    (Nat.mul_le_mul (Nat.le_of_lt h) (Nat.add_le_add_right (Nat.le_of_lt h) 2))

section cast
variable {R : Type} (K : DetChain.CRing R)

theorem sN_cast (f : Nat → Nat) : ∀ n, cN K (sN f n) = QBinom.sumN K (fun j => cN K (f j)) n
  | 0 => rfl
  | n + 1 => by
    show cN K (sN f n + f n) = K.add (QBinom.sumN K (fun j => cN K (f j)) n) (cN K (f n))
    rw [cN_add, sN_cast f n]

theorem pw_c (a : Nat) : ∀ n, cN K (a ^ n) = pwR K (cN K a) n
  | 0 => SU2CharExp.cN_one K
  | n + 1 => by
    show cN K (a ^ n * a) = K.mul (pwR K (cN K a) n) (cN K a)
    rw [SU2CharExp.cN_mul, pw_c a n]

/-- b^E Q^e = a^e b^(E−e) -/
theorem frac (Q : R) (a b E e : Nat) (hq : K.mul Q (cN K b) = cN K a) (h : e ≤ E) :
    K.mul (cN K (b ^ E)) (pwR K Q e) = cN K (a ^ e * b ^ (E - e)) := by
  have p : ∀ n, K.mul (pwR K Q n) (pwR K (cN K b) n) = pwR K (cN K a) n := fun n => by
    induction n with
    | zero => show K.mul K.one K.one = K.one; lib_ring
    | succ n ih =>
      show K.mul (K.mul (pwR K Q n) Q) (K.mul (pwR K (cN K b) n) (cN K b)) = K.mul (pwR K (cN K a) n) (cN K a)
      rw [← ih, ← hq]
      lib_ring
  have s : cN K (b ^ E) = K.mul (pwR K (cN K b) (E - e)) (pwR K (cN K b) e) := by
    rw [pw_c, ← GKS.pwR_add, LibNatSub.sub_add h]
  rw [s, SU2CharExp.cN_mul, pw_c K a, pw_c K b, ← p e]
  lib_ring

theorem list_cast (Q : R) (a b L j : Nat) (hq : K.mul Q (cN K b) = cN K a) (h : j < L) :
    K.mul (cN K (b ^ ex L)) (SecondRingC1.hH K Q j) = cN K (hN a b L j) := by
  have f := frac K Q a b (ex L) (ex j) hq (ex_mono j L h)
  unfold hN
  rw [SU2CharExp.cN_mul K (j + 1), ← f]
  show K.mul _ (K.mul (cN K (j + 1)) (pwR K Q (j * (j + 2) + j * (j + 2)))) = _
  show K.mul (cN K (b ^ ex L)) (K.mul (cN K (j + 1)) (pwR K Q (ex j))) = _
  lib_ring

theorem prod_cast (Q : R) (a b L n : Nat) (hq : K.mul Q (cN K b) = cN K a) :
    K.mul (K.mul (cN K (b ^ ex L)) (cN K (b ^ ex L))) (SecondRingC1.C K (SecondRingC1.hH K Q) L n) = cN K (pN a b L n) := by
  unfold SecondRingC1.C pN
  rw [sN_cast, ← QBinom.sumN_mul K]
  apply SecondRing.sumN_ext_lt K _ _ L
  intro j hj
  rw [sN_cast, ← QBinom.sumN_mul K]
  apply SecondRing.sumN_ext_lt K _ _ L
  intro k hk
  rw [SU2CharExp.cN_mul K (Fusion.cg j k n), SU2CharExp.cN_mul K (hN a b L j), ← list_cast K Q a b L j hq hj, ← list_cast K Q a b L k hq hk]
  lib_ring

theorem ref_cast (Q : R) (a b E m : Nat) (hq : K.mul Q (cN K b) = cN K a) (h : m * (m + 2) ≤ E) :
    K.mul (cN K (b ^ E)) (HeatLRUpperK.kQ K Q m) = cN K (kN a b E m) := by
  have f := frac K Q a b E (m * (m + 2)) hq h
  unfold kN
  rw [SU2CharExp.cN_mul K (m + 1), ← f]
  show K.mul _ (K.mul (cN K (m + 1)) (pwR K Q (m * (m + 2)))) = _
  lib_ring

/-- the exponent for the row n -/
def Fe (n : Nat) : Nat := (n + 1) * (n + 1 + 2)

theorem fe0 (n : Nat) : n * (n + 2) ≤ Fe n :=
  Nat.mul_le_mul (Nat.le_succ n) (Nat.add_le_add_right (Nat.le_succ n) 2)

/-- the common factor -/
def cf (b L n : Nat) : R := K.mul (K.mul (cN K (b ^ ex L)) (cN K (b ^ ex L))) (cN K (b ^ Fe n))

/-- **one side of the row law as the cast of a natural number** -/
theorem up_cast (Q : R) (a b L n i m : Nat) (hq : K.mul Q (cN K b) = cN K a) (h : m * (m + 2) ≤ Fe n) :
    K.mul (cf K b L n) (K.mul (SecondRingC1.C K (SecondRingC1.hH K Q) L i) (HeatLRUpperK.kQ K Q m)) = cN K (pN a b L i * kN a b (Fe n) m) := by
  rw [SU2CharExp.cN_mul, ← prod_cast K Q a b L i hq, ← ref_cast K Q a b (Fe n) m hq h]
  unfold cf
  lib_ring

end cast

/-! ## the rationals -/

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing

theorem hdecQ (x : Q) : x = ratR.zero ∨ x ≠ ratR.zero := by
  cases h : AutoRun.nzQ x with
  | true => exact Or.inr (AutoRun.nz_true x h)
  | false => exact Or.inl (AutoRun.nz_false x h)

theorem oneQ_ne : ratR.one ≠ ratR.zero := HaarGenS.one_ne

theorem harchQ (δ C : Q) (h0 : ratO.le ratR.zero δ) (hn : δ ≠ ratR.zero) : ∃ n : Nat, ¬ ratO.le (ratR.mul (cN ratR n) δ) C := by
  obtain ⟨n, hN⟩ := LibRatArch.rat_arch (ratR.add (ratR.mul C (WilsonZdE.ratF.inv δ)) ratR.one)
  refine ⟨n, fun h => hn (ratO.le_antisymm _ _ ?_ h0)⟩
  have a : ratO.le ratR.zero (LibRing.sub ratR (cN ratR n) (ratR.add (ratR.mul C (WilsonZdE.ratF.inv δ)) ratR.one)) := BoxConv.le0 hN
  have e := WilsonZdE.ratF.mul_inv δ hn
  have w := ratO.mul_nonneg _ _ h0 a
  refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ w (UVRec.to_sub ratR ratO _ _ h)) ?_
  unfold LibRing.sub
  generalize cN ratR n = m
  generalize WilsonZdE.ratF.inv δ = i at e ⊢
  have s : ratR.mul δ (ratR.add m (ratR.neg (ratR.add (ratR.mul C i) ratR.one)))
      = ratR.add (ratR.mul δ m) (ratR.neg (ratR.add (ratR.mul C (ratR.mul δ i)) δ)) := by lib_ring
  rw [s, e]
  lib_ring

/-- casts into an ordered field reflect the order -/
theorem reflect {R : Type} (K : DetChain.CRing R) (O : ORing K) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x y : Nat)
    (h : O.le (cN K x) (cN K y)) : x ≤ y := by
  cases Nat.lt_or_ge y x with
  | inr g => exact g
  | inl g =>
    have a := O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 (y + 1) x g) h
    have b : O.le K.one K.zero := UVRec.of_cert K O _ _ _ (UVRec.to_sub K O _ _ a) (by
      show _ = K.add (cN K y) (K.neg (K.add K.one (cN K y)))
      lib_ring)
    exact absurd (O.le_antisymm _ _ b h1) h10

theorem cf_pos {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (b L n : Nat) (hb : 1 ≤ b) : YMChain.Pos K O (cf K b L n) := by
  have p := fun k => SU2CharExp.pos_of_ge_one K O h1 h10 _ (HeatLadder.one_le_pow b hb k)
  exact B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (p _) (p _)) (p _)

/-- **the inequality between natural numbers** -/
theorem nat_law (a b : Nat) (ha : 1 ≤ a) (hab : a < b) (n L : Nat) :
    pN a b L (n + 1) * kN a b (Fe n) n ≤ pN a b L n * kN a b (Fe n) (n + 1) := by
  have h1 := IntBox.one_nn'
  have h10 := oneQ_ne
  have hb : 1 ≤ b := Nat.le_trans ha (Nat.le_of_lt hab)
  have pa := SU2CharExp.pos_of_ge_one ratR ratO h1 h10 a ha
  have pb := SU2CharExp.pos_of_ge_one ratR ratO h1 h10 b hb
  have eb := WilsonZdE.ratF.mul_inv _ pb.2
  have pi : YMChain.Pos ratR ratO (WilsonZdE.ratF.inv (cN ratR b)) :=
    ⟨WilsonZdE.ratF.inv_pos _ pb.1 pb.2, OField.inv_ne ratR ratO WilsonZdE.ratF _ pb.2 h10⟩
  have hQ := B2Box.pos_mul ratR ratO _ _ pa pi
  have hq : ratR.mul (ratR.mul (cN ratR a) (WilsonZdE.ratF.inv (cN ratR b))) (cN ratR b) = cN ratR a := by
    rw [show ratR.mul (ratR.mul (cN ratR a) (WilsonZdE.ratF.inv (cN ratR b))) (cN ratR b)
      = ratR.mul (cN ratR a) (ratR.mul (cN ratR b) (WilsonZdE.ratF.inv (cN ratR b))) by lib_ring, eb]
    lib_ring
  have hd : YMChain.Pos ratR ratO (ratR.add ratR.one (ratR.neg (ratR.mul (cN ratR a) (WilsonZdE.ratF.inv (cN ratR b))))) := by
    obtain ⟨c, hc⟩ := LibNatSub.le_ex hab
    have pc := SU2CharExp.pos_of_ge_one ratR ratO h1 h10 (c + 1) (Nat.succ_le_succ (Nat.zero_le _))
    have e : ratR.add ratR.one (ratR.neg (ratR.mul (cN ratR a) (WilsonZdE.ratF.inv (cN ratR b))))
        = ratR.mul (cN ratR (c + 1)) (WilsonZdE.ratF.inv (cN ratR b)) := by
      have hb' : cN ratR b = ratR.add (cN ratR a) (cN ratR (c + 1)) := by
        rw [← cN_add]
        exact congrArg (cN ratR) (hc.trans (Nat.succ_add a c))
      generalize WilsonZdE.ratF.inv (cN ratR b) = i at eb ⊢
      rw [hb'] at eb
      rw [← eb]
      lib_ring
    rw [e]
    exact B2Box.pos_mul ratR ratO _ _ pc pi
  have law := VLrClose.lr_upper_all5 ratR ratO h1 h10 hdecQ harchQ WilsonZdE.ratF _ hQ.1 hQ.2 hd n L
  have cp := cf_pos ratR ratO WilsonZdE.ratF h1 h10 b L n hb
  have m := N0CellC.mul_le_l ratR ratO _ _ _ cp.1 law
  rw [up_cast ratR _ a b L n (n + 1) n hq (fe0 n), up_cast ratR _ a b L n n (n + 1) hq (Nat.le_refl _)] at m
  exact reflect ratR ratO h1 h10 _ _ m

/-- **the row law at a rational base in every ordered field** -/
theorem upper_rat {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (Q : R) (a b : Nat) (ha : 1 ≤ a) (hab : a < b) (hq : K.mul Q (cN K b) = cN K a) (n L : Nat) :
    DecLR.LRat K O (SecondRingC1.C K (SecondRingC1.hH K Q) L) (HeatLRUpperK.kQ K Q) n := by
  have hb : 1 ≤ b := Nat.le_trans ha (Nat.le_of_lt hab)
  have m := SU2CharExp.cN_mono K O h1 _ _ (nat_law a b ha hab n L)
  rw [← up_cast K Q a b L n (n + 1) n hq (fe0 n), ← up_cast K Q a b L n n (n + 1) hq (Nat.le_refl _)] at m
  have cp := cf_pos K O F h1 h10 b L n hb
  show O.le _ _
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ cp
  exact O.le_trans _ _ _ (UVRec.to_sub K O _ _ m) (TripleE.le_of_eq' K O _ _ (by lib_ring))

end UpperRat

#print axioms UpperRat.up_cast
#print axioms UpperRat.hdecQ
#print axioms UpperRat.harchQ
#print axioms UpperRat.nat_law
#print axioms UpperRat.upper_rat
