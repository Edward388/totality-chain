/-
  lib/ASStep.lean — T46 shared library (G1597e): one Artin–Schreier step on finite-field data.

    as_step        FFData R (characteristic p = p1 + 1)  ⇒  ∃ c, FFData on TP R p1 (the ring R[x]/(x^p − x − c)),
                   same characteristic, |U′| + 1 = (|U| + 1)^p
  c is any element with nonzero trace (LibASTrace.trc_ex); the field property is LibASNorm.as_nozd + Frobenius period.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASNorm
import lib.ASTrace
import lib.CharNZ
import lib.KumTower

namespace LibASStep
open DetChain LibRing LibTPoly LibKumRing LibKumFrob LibKumNorm LibMonicQuot LibASRing LibQMono LibASFrob LibASFixed
  LibASNorm LibASTrace LibKumUnits LibKumTower

theorem ex_succ : ∀ n : Nat, 1 ≤ n → ∃ m, n = m + 1
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | m + 1, _ => ⟨m, rfl⟩

theorem ex_two : ∀ n : Nat, 2 ≤ n → ∃ m, n = m + 2
  | 0, h => absurd h (Nat.not_succ_le_zero 1)
  | 1, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero 0)
  | m + 2, _ => ⟨m, rfl⟩

theorem len_pos {T : Type} {x : T} : ∀ {l : List T}, x ∈ l → 1 ≤ l.length
  | [], h => nomatch h
  | _ :: _, _ => Nat.succ_le_succ (Nat.zero_le _)

/-- **One Artin–Schreier step.** -/
theorem as_step {R : Type} (F : FFData R) :
    ∃ G : FFData (TP R F.p1), G.p1 = F.p1 ∧
      (erase G.dec G.K.zero G.els).length + 1 = ((erase F.dec F.K.zero F.els).length + 1) ^ (F.p1 + 1) := by
  letI : DecidableEq R := F.dec
  let K := F.K
  let p1 := F.p1
  let U := erase F.dec F.K.zero F.els
  have hall : ∀ x, x ≠ K.zero → x ∈ U := fun x hx => mem_erase F.dec F.K.zero hx (F.comp x)
  -- p ≥ 2
  have hN : 1 ≤ p1 := by
    show 1 ≤ F.p1
    cases h : F.p1 with
    | zero =>
      have hc := F.hch
      rw [h] at hc
      exact absurd (show K.one = K.zero by rw [show K.one = K.add K.one K.zero by lib_ring]; exact hc) F.one_ne
    | succ q => exact Nat.succ_le_succ (Nat.zero_le q)
  -- e ≥ 1
  have hU1 : 1 ≤ U.length := len_pos (hall K.one F.one_ne)
  have he : 1 ≤ F.e := by
    cases h : F.e with
    | zero =>
      have hq := F.hQ
      rw [h] at hq
      exact absurd (Nat.le_of_succ_le_succ (show U.length + 1 ≤ 0 + 1 from Nat.le_of_eq hq))
        (fun h0 => absurd (Nat.le_trans hU1 h0) (Nat.not_succ_le_zero 0))
    | succ q => exact Nat.succ_le_succ (Nat.zero_le q)
  obtain ⟨e1, he1⟩ := ex_succ F.e he
  have hlen : F.els.length = (p1 + 1) ^ (e1 + 1) := by rw [← len_units F, ← he1]; exact F.hQ
  -- c with nonzero trace
  obtain ⟨c, hc⟩ := trc_ex K p1 F.dec F.nozd F.one_ne F.hp F.hch hN F.els F.dist e1 hlen
  have hF : ∀ a : R, pw K a ((p1 + 1) ^ F.e) = a := fun a => by
    rw [← F.hQ]; exact LibKumNonres.fermat_all K U hall F.fer a
  have hUn : ∀ k, 1 ≤ k → k ≤ p1 → ∃ w, K.mul (K.mul (castN K k) (trc K p1 c F.e)) w = K.one := fun k h1 hk => by
    have hk0 := LibCharNZ.castN_ne K p1 F.hp F.hch F.one_ne k h1 hk
    have hT : trc K p1 c F.e ≠ K.zero := by rw [he1]; exact hc
    have hne : K.mul (castN K k) (trc K p1 c F.e) ≠ K.zero := fun h0 =>
      match F.nozd _ _ h0 with
      | Or.inl h => hk0 h
      | Or.inr h => hT h
    exact LibKumNonres.inv_of_fermat K U hall F.fer _ hne
  have hQ2 : 2 ≤ (p1 + 1) ^ F.e := by rw [he1]; exact two_le_pow p1 hN e1
  obtain ⟨q2, hq2⟩ := ex_two _ hQ2
  have hz : NoZD (asR K p1 c hN) := as_nozd K p1 F.hp F.hch c hN F.e hF hUn F.nozd q2 hq2
  let K' := asR K p1 c hN
  let d' : DecidableEq (TP R p1) := decTP p1
  let els' := allTP F.els p1
  have hlen' : (erase d' K'.zero els').length + 1 = (U.length + 1) ^ (p1 + 1) := by
    rw [← len_eq, len_erase d' K'.zero (mem_allTP F.comp p1 _) (dist_allTP F.dist p1), len_allTP, len_eq, len_units F]
  have hone : K'.one ≠ K'.zero := fun h => F.one_ne (by
    have e1 := congrArg (fun z => coeff K p1 z 0) h
    have a1 : coeff K p1 K'.one 0 = K.one := coeff_build K p1 _ 0 (Nat.zero_le p1)
    have a0 : coeff K p1 K'.zero 0 = K.zero := coeff_build K p1 _ 0 (Nat.zero_le p1)
    exact a1.symm.trans (e1.trans a0))
  have hch' : castN K' (p1 + 1) = K'.zero := by
    show castN (qR K p1 (asg K c) (asg_supp K p1 c hN)) (p1 + 1) = (qR K p1 (asg K c) (asg_supp K p1 c hN)).zero
    rw [castN_q, F.hch]; exact mono0_zeroQ K p1 (asg K c) (asg_supp K p1 c hN)
  have hQ' : (erase d' K'.zero els').length + 1 = (p1 + 1) ^ (F.e * (p1 + 1)) := by rw [hlen', F.hQ, pow_pow]
  have hf : ∀ x, pw K' x ((erase d' K'.zero els').length + 1) = x := fun x => by
    rw [hlen', F.hQ]; exact frob_periodA K p1 F.hp F.hch c hN F.e hF x
  refine ⟨FFData.mk K' d' els' (mem_allTP F.comp p1) (dist_allTP F.dist p1) hz hone (fun x hx => ?_) p1 F.hp hch' (F.e * (p1 + 1)) hQ', rfl, hlen'⟩
  have hx0 := ne_of_mem_erase d' K'.zero hx
  have hfx := hf x
  have z : K'.mul x (LibRing.sub K' (pw K' x (erase d' K'.zero els').length) K'.one) = K'.zero := by
    have e2 : K'.mul x (LibRing.sub K' (pw K' x (erase d' K'.zero els').length) K'.one)
        = LibRing.sub K' (K'.mul (pw K' x (erase d' K'.zero els').length) x) x := by lib_ring
    rw [e2]
    have e3 : K'.mul (pw K' x (erase d' K'.zero els').length) x = pw K' x ((erase d' K'.zero els').length + 1) := rfl
    rw [e3, hfx]; lib_ring
  cases hz _ _ z with
  | inl h => exact absurd h hx0
  | inr h =>
    rw [show pw K' x (erase d' K'.zero els').length
      = K'.add (LibRing.sub K' (pw K' x (erase d' K'.zero els').length) K'.one) K'.one by lib_ring, h]; lib_ring

end LibASStep

#print axioms LibASStep.as_step

#print axioms LibASStep.ex_succ
#print axioms LibASStep.ex_two
#print axioms LibASStep.len_pos
