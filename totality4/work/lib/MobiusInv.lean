/-
  lib/MobiusInv.lean — T46 shared library, cycles 294–295: Möbius inversion.

    dvdB e m           md e m = 0 (Bool)
    sum_filt_cond      Σ_{filt p l} f = Σ_l [p] f
    divs_sub           m ∣ n, 0 < m ⇒ Σ_{e ∣ m} h(e) = Σ_{e ∣ n} [e ∣ m] h(e)
    dvdB_cof           d ∣ n, d, e > 0 ⇒ [e ∣ n/d] = [d e ∣ n]
    mobius_inv         Σ_{d ∣ n} μ(d) Σ_{e ∣ n/d} F(e) = F(n)            (cycle 295)
  Lean 4 core only, no axioms.
-/
import lib.Mobius
import lib.DivisorsDist
import lib.CharOrth

namespace LibMobiusInv
open DetChain LibRing LibSum LibSemi LibDivs LibMod LibMobius LibDist LibLegSum

def dvdB (e m : Nat) : Bool := Nat.beq (md e m) 0

theorem dvd_of_dvdB {e m : Nat} (he : 0 < e) (h : dvdB e m = true) : e ∣ m := dvd_of_md_zero (n := e) (beq_true h)
theorem dvdB_of_dvd {e m : Nat} (he : 0 < e) (h : e ∣ m) : dvdB e m = true := by
  unfold dvdB; rw [md_zero_of_dvd he h]; rfl

theorem dvd_trans' {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨k, hk⟩ := h1; obtain ⟨l, hl⟩ := h2
  exact ⟨k * l, by rw [hl, hk]; lib_nat⟩

variable {R : Type} (K : CRing R)

theorem sum_filt_cond (p : Nat → Bool) (f : Nat → R) : ∀ l : List Nat,
    sum (toSemi K) f (filt p l) = sum (toSemi K) (fun a => cond (p a) (f a) K.zero) l
  | [] => rfl
  | a :: l => by
    show sum (toSemi K) f (cond (p a) (a :: filt p l) (filt p l)) = K.add (cond (p a) (f a) K.zero) _
    cases p a with
    | true => show K.add (f a) _ = K.add (f a) _; rw [sum_filt_cond p f l]
    | false => show sum (toSemi K) f (filt p l) = K.add K.zero _; rw [sum_filt_cond p f l]; lib_ring

/-- **m ∣ n ⇒ divisor sum of m = filtered sum over divisors of n.** -/
theorem divs_sub (h : Nat → R) {m n : Nat} (hm : 0 < m) (hmn : m ∣ n) (hn : 0 < n) :
    sum (toSemi K) h (divs m) = sum (toSemi K) (fun e => cond (dvdB e m) (h e) K.zero) (divs n) := by
  rw [← sum_filt_cond K (fun e => dvdB e m) h (divs n)]
  apply LibCharOrth.sum_dist_eq K h _ _ (LibDivsDist.divs_dist m) (dist_filt _ (LibDivsDist.divs_dist n))
  · intro e he
    obtain ⟨h1, h2⟩ := mem_divs he
    exact filt_mem (divs_of hn h1 (dvd_trans' h2 hmn)) (dvdB_of_dvd h1 h2)
  · intro e he
    obtain ⟨he1, he2⟩ := mem_filt he
    have h1 := (mem_divs he1).1
    exact divs_of hm h1 (dvd_of_dvdB h1 he2)

theorem pos_of_mem {n e : Nat} (h : e ∈ divs n) : 0 < e := (mem_divs h).1

theorem dvdB_cof {n d e : Nat} (hn : 0 < n) (hd : 0 < d) (he : 0 < e) (hdn : d ∣ n) :
    dvdB e (LibDivSum.cof n d) = dvdB (d * e) n := by
  have hc := LibDivSum.cof_spec hd hdn
  have hde : 0 < d * e := Nat.mul_pos hd he
  cases h1 : dvdB e (LibDivSum.cof n d) with
  | true =>
    obtain ⟨k, hk⟩ := dvd_of_dvdB he h1
    exact (dvdB_of_dvd hde ⟨k, by rw [← hc, hk]; lib_nat⟩).symm
  | false =>
    cases h2 : dvdB (d * e) n with
    | false => rfl
    | true =>
      obtain ⟨k, hk⟩ := dvd_of_dvdB hde h2
      have : d * (e * k) = d * LibDivSum.cof n d := by rw [hc, hk]; lib_nat
      have e2 := Nat.eq_of_mul_eq_mul_left hd this
      rw [dvdB_of_dvd he ⟨k, e2.symm⟩] at h1; exact Bool.noConfusion h1

theorem mu_divs_cof (n e : Nat) (hn : 0 < n) (he : e ∈ divs n) :
    sum (toSemi K) (fun d => mu K d) (divs (LibDivSum.cof n e)) = indK (toSemi K) (decide (e = n)) := by
  have he0 := pos_of_mem he
  have hc := LibDivSum.cof_spec he0 (mem_divs he).2
  have hcp := LibDivSum.cof_pos hn he0 (mem_divs he).2
  obtain ⟨c, ec⟩ := LibNatSub.le_ex hcp
  cases c with
  | zero =>
    have : e = n := by rw [← hc, ec]; lib_nat
    rw [ec, decide_eq_true this]; exact mu_sum_one K
  | succ c' =>
    have hne : e ≠ n := fun h => by
      rw [ec] at hc
      have h2 : e * (c' + 2) = e * 1 := by
        have : e * (1 + (c' + 1)) = n := hc
        rw [show e * (c' + 2) = e * (1 + (c' + 1)) by lib_nat, this, ← h]; lib_nat
      have h3 := Nat.eq_of_mul_eq_mul_left he0 h2
      exact Nat.noConfusion (Nat.succ.inj h3)
    rw [ec, decide_eq_false hne, mu_sum K (1 + (c' + 1)) (by show 2 ≤ 1 + (c' + 1); rw [show 1 + (c' + 1) = c' + 2 by lib_nat]; exact Nat.le_add_left 2 c')]
    rfl

/-- **Möbius inversion.** Σ_{d ∣ n} μ(d) Σ_{e ∣ n/d} F(e) = F(n). -/
theorem mobius_inv (n : Nat) (hn : 0 < n) (F : Nat → R) :
    sum (toSemi K) (fun d => K.mul (mu K d) (sum (toSemi K) F (divs (LibDivSum.cof n d)))) (divs n) = F n := by
  have step1 : ∀ d, d ∈ divs n → K.mul (mu K d) (sum (toSemi K) F (divs (LibDivSum.cof n d)))
      = sum (toSemi K) (fun e => K.mul (mu K d) (cond (dvdB (d * e) n) (F e) K.zero)) (divs n) := by
    intro d hd
    have hd0 := pos_of_mem hd
    rw [divs_sub K F (LibDivSum.cof_pos hn hd0 (mem_divs hd).2) (LibDivSum.cof_dvd hd0 (mem_divs hd).2) hn]
    rw [show K.mul (mu K d) (sum (toSemi K) (fun e => cond (dvdB e (LibDivSum.cof n d)) (F e) K.zero) (divs n))
      = sum (toSemi K) (fun e => K.mul (mu K d) (cond (dvdB e (LibDivSum.cof n d)) (F e) K.zero)) (divs n) from mul_sum (toSemi K) _ _ _]
    apply sum_ext_mem (toSemi K); intro e he
    rw [dvdB_cof hn hd0 (pos_of_mem he) (mem_divs hd).2]
  rw [sum_ext_mem (toSemi K) _ _ _ step1, sum_swap (toSemi K)]
  have step2 : ∀ e, e ∈ divs n → sum (toSemi K) (fun d => K.mul (mu K d) (cond (dvdB (d * e) n) (F e) K.zero)) (divs n)
      = K.mul (indK (toSemi K) (decide (e = n))) (F e) := by
    intro e he
    have he0 := pos_of_mem he
    have : sum (toSemi K) (fun d => K.mul (mu K d) (cond (dvdB (d * e) n) (F e) K.zero)) (divs n)
        = K.mul (sum (toSemi K) (fun d => cond (dvdB d (LibDivSum.cof n e)) (mu K d) K.zero) (divs n)) (F e) := by
      rw [show K.mul (sum (toSemi K) (fun d => cond (dvdB d (LibDivSum.cof n e)) (mu K d) K.zero) (divs n)) (F e)
        = sum (toSemi K) (fun d => K.mul (cond (dvdB d (LibDivSum.cof n e)) (mu K d) K.zero) (F e)) (divs n) from sum_mul (toSemi K) _ _ _]
      apply sum_ext_mem (toSemi K); intro d hd
      rw [dvdB_cof hn he0 (pos_of_mem hd) (mem_divs he).2, Nat.mul_comm e d]
      cases dvdB (d * e) n
      · show K.mul (mu K d) K.zero = K.mul K.zero (F e); lib_ring
      · show K.mul (mu K d) (F e) = K.mul (mu K d) (F e); rfl
    rw [this, ← divs_sub K (fun d => mu K d) (LibDivSum.cof_pos hn he0 (mem_divs he).2) (LibDivSum.cof_dvd he0 (mem_divs he).2) hn,
      mu_divs_cof K n e hn he]
  rw [sum_ext_mem (toSemi K) _ _ _ step2]
  exact pickK (toSemi K) (divs n) n (LibCharOrth.onehot_of_dist K n (divs n) (LibDivsDist.divs_dist n)
    (divs_of hn (Nat.le_refl 1 |> fun _ => hn) ⟨1, by lib_nat⟩)) F

end LibMobiusInv

#print axioms LibMobiusInv.sum_filt_cond
#print axioms LibMobiusInv.divs_sub
#print axioms LibMobiusInv.dvdB_cof
#print axioms LibMobiusInv.mu_divs_cof
#print axioms LibMobiusInv.mobius_inv

#print axioms LibMobiusInv.dvd_of_dvdB
#print axioms LibMobiusInv.dvdB_of_dvd
#print axioms LibMobiusInv.dvd_trans'
#print axioms LibMobiusInv.pos_of_mem
