/-
  lib/ABoxCheck.lean — T46 shared library (a verified certificate checker for odd perfect numbers with given primes):
    Cert             low | up | forced i q | empty i | split i v l r
    box              one exponent range [lo, hi] (hi = none: unbounded) per prime
    checkC Ps B c    leaves: low  = lower bound from the minimal exponents exceeds 2 (ASigLower)
                             up   = upper bound with exact factors at exact exponents is below 2 (ASigUpper)
                             forced i q = exponent i is exact, q odd prime, q ∣ σ(p_i^e), q not among the primes (APerfDvd)
                             empty i = no exponent in range i is even or (p ≡ 1 mod 4 and ≡ 1 mod 4)  (Euler)
                     split i v: a_i ≤ v  or  a_i ≥ v + 1
    check_sound      checkC Ps B c = true, the primes p_i = P_i + 1 of n (P-values Ps), exponents in B, Euler's
                     condition entrywise, n perfect  ⇒  False
    not_perfect_box  the same from distinct odd primes with exponents ≥ 1 (box all [1, ∞))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ANoSetCheck
import lib.ASigUpper
import lib.APerfDvd

namespace LibABoxCheck
open DetChain LibInt LibMod LibAOddPerfectList LibAOddEuler LibASigLower LibASigUpper LibAPerfDvd
open LibAPowCycle LibANoSetCheck LibANoSets

inductive Cert where
  | low
  | up
  | forced (i q : Nat)
  | empty (i : Nat)
  | split (i v : Nat) (l r : Cert)

/-! ### Skeletons: bounds only read the primes -/

def skel : List Nat → List (Nat × Nat)
  | [] => []
  | P :: Ps => (P, 0) :: skel Ps

theorem pm_skel (L : List (Nat × Nat)) : ∀ ms : List Nat, pmL L ms = pmL (skel (fstL L)) ms := by
  induction L with
  | nil => intro ms; rfl
  | cons x L ih =>
    intro ms
    cases ms with
    | nil => rfl
    | cons m ms => exact congrArg ((x.1 + 1) ^ m * ·) (ih ms)

theorem sg_skel (L : List (Nat × Nat)) : ∀ ms : List Nat, sgL L ms = sgL (skel (fstL L)) ms := by
  induction L with
  | nil => intro ms; rfl
  | cons x L ih =>
    intro ms
    cases ms with
    | nil => rfl
    | cons m ms => exact congrArg (sg (x.1 + 1) m * ·) (ih ms)

theorem uN_skel (L : List (Nat × Nat)) : ∀ ms : List UMode, uN L ms = uN (skel (fstL L)) ms := by
  induction L with
  | nil => intro ms; rfl
  | cons x L ih =>
    intro ms
    cases ms with
    | nil => rfl
    | cons m ms =>
      cases m with
      | free B => exact congrArg ((B + 1) * ·) (ih ms)
      | exact e => exact congrArg (sg (x.1 + 1) e * ·) (ih ms)

theorem uD_skel (L : List (Nat × Nat)) : ∀ ms : List UMode, uD L ms = uD (skel (fstL L)) ms := by
  induction L with
  | nil => intro ms; rfl
  | cons x L ih =>
    intro ms
    cases ms with
    | nil => rfl
    | cons m ms =>
      cases m with
      | free B => exact congrArg (B * ·) (ih ms)
      | exact e => exact congrArg ((x.1 + 1) ^ e * ·) (ih ms)

/-! ### Boxes -/

abbrev Box := List (Nat × Option Nat)

def hiOK : Option Nat → Nat → Prop
  | none, _ => True
  | some h, a => a ≤ h

def inB : List (Nat × Nat) → Box → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | x :: L, b :: B => b.1 ≤ x.2 ∧ hiOK b.2 x.2 ∧ inB L B

def loL : Box → List Nat
  | [] => []
  | b :: B => b.1 :: loL B

theorem low_of_inB : ∀ (L : List (Nat × Nat)) (B : Box), inB L B → lowP L (loL B)
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: L, _ :: B, h => ⟨h.1, low_of_inB L B h.2.2⟩

def exactAt : Option Nat → Nat → Bool
  | none, _ => false
  | some h, lo => Nat.beq h lo

def modeOf (P : Nat) (b : Nat × Option Nat) : UMode := cond (exactAt b.2 b.1) (UMode.exact b.1) (UMode.free P)

def modesOf : List Nat → Box → List UMode
  | [], _ => []
  | _ :: _, [] => []
  | P :: Ps, b :: B => modeOf P b :: modesOf Ps B

theorem exact_eq {o : Option Nat} {lo a : Nat} (he : exactAt o lo = true) (h1 : lo ≤ a) (h2 : hiOK o a) : a = lo := by
  cases o with
  | none => exact Bool.noConfusion he
  | some h =>
    have e : h = lo := Nat.eq_of_beq_eq_true he
    have h2' : a ≤ h := h2
    rw [e] at h2'
    exact Nat.le_antisymm h2' h1

theorem valid_modes : ∀ (L : List (Nat × Nat)) (B : Box), primesP L → inB L B → validU L (modesOf (fstL L) B)
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | x :: L, b :: B, hp, h => by
    show validU (x :: L) (modeOf x.1 b :: modesOf (fstL L) B)
    unfold modeOf
    cases he : exactAt b.2 b.1 with
    | true => exact ⟨exact_eq he h.1 h.2.1, valid_modes L B hp.2 h.2.2⟩
    | false => exact ⟨Nat.le_of_lt_succ hp.1.1, Nat.le_refl _, valid_modes L B hp.2 h.2.2⟩

/-! ### Index access -/

def nthB : Box → Nat → Nat × Option Nat
  | [], _ => (0, none)
  | b :: _, 0 => b
  | _ :: B, i + 1 => nthB B i

def setHi : Box → Nat → Nat → Box
  | [], _, _ => []
  | b :: B, 0, v => (b.1, some v) :: B
  | b :: B, i + 1, v => b :: setHi B i v

def setLo : Box → Nat → Nat → Box
  | [], _, _ => []
  | b :: B, 0, v => (v + 1, b.2) :: B
  | b :: B, i + 1, v => b :: setLo B i v

theorem len_fst : ∀ L : List (Nat × Nat), (fstL L).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_fst L)

theorem inB_nth : ∀ (L : List (Nat × Nat)) (B : Box) (i : Nat), inB L B → i < L.length →
    (nthB B i).1 ≤ (nthP L i).2 ∧ hiOK (nthB B i).2 (nthP L i).2
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, 0, h, _ => ⟨h.1, h.2.1⟩
  | _ :: L, _ :: B, i + 1, h, hi => inB_nth L B i h.2.2 (Nat.lt_of_succ_lt_succ hi)

theorem entry_nth : ∀ (L : List (Nat × Nat)) (i : Nat), i < L.length → entryP (nthP L i) L
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => Or.inl rfl
  | _ :: L, i + 1, hi => Or.inr (entry_nth L i (Nat.lt_of_succ_lt_succ hi))

theorem prime_nth : ∀ (L : List (Nat × Nat)) (i : Nat), primesP L → i < L.length →
    LibPrimePow.Prime ((nthP L i).1 + 1)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, hp, _ => hp.1
  | _ :: L, i + 1, hp, hi => prime_nth L i hp.2 (Nat.lt_of_succ_lt_succ hi)

theorem setHi_in : ∀ (L : List (Nat × Nat)) (B : Box) (i v : Nat), inB L B → i < L.length → (nthP L i).2 ≤ v →
    inB L (setHi B i v)
  | [], _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h, _, _ => h.elim
  | _ :: _, _ :: _, 0, _, h, _, hv => ⟨h.1, hv, h.2.2⟩
  | _ :: L, _ :: B, i + 1, v, h, hi, hv => ⟨h.1, h.2.1, setHi_in L B i v h.2.2 (Nat.lt_of_succ_lt_succ hi) hv⟩

theorem setLo_in : ∀ (L : List (Nat × Nat)) (B : Box) (i v : Nat), inB L B → i < L.length → v + 1 ≤ (nthP L i).2 →
    inB L (setLo B i v)
  | [], _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h, _, _ => h.elim
  | _ :: _, _ :: _, 0, _, h, _, hv => ⟨hv, h.2.1, h.2.2⟩
  | _ :: L, _ :: B, i + 1, v, h, hi, hv => ⟨h.1, h.2.1, setLo_in L B i v h.2.2 (Nat.lt_of_succ_lt_succ hi) hv⟩

/-! ### Euler admissibility -/

def admB (P e : Nat) : Bool := Nat.beq (e % 2) 0 || (Nat.beq ((P + 1) % 4) 1 && Nat.beq (e % 4) 1)

def admP (x : Nat × Nat) : Prop := special x ∨ evenE x

theorem mod_lin {m k r : Nat} (hm : 0 < m) (hr : r < m) : (m * k + r) % m = r :=
  (md_eq_mod hm _).symm.trans (md_unique hr rfl).1

theorem adm_true {x : Nat × Nat} (h : admP x) : admB x.1 x.2 = true := by
  cases h with
  | inr ev =>
    obtain ⟨j, hj⟩ := ev
    have e : x.2 % 2 = 0 := by rw [hj]; exact mod_lin (m := 2) (k := j) (r := 0) (by decide) (by decide)
    show (Nat.beq (x.2 % 2) 0 || _) = true
    rw [e]; rfl
  | inl sp =>
    obtain ⟨⟨R, hR⟩, ⟨t, ht⟩⟩ := sp
    have e1 : (x.1 + 1) % 4 = 1 := by rw [hR]; exact mod_lin (by decide) (by decide)
    have e2 : x.2 % 4 = 1 := by rw [ht]; exact mod_lin (by decide) (by decide)
    show (Nat.beq (x.2 % 2) 0 || (Nat.beq ((x.1 + 1) % 4) 1 && Nat.beq (x.2 % 4) 1)) = true
    rw [e1, e2]
    cases Nat.beq (x.2 % 2) 0 <;> rfl

theorem adm_nth : ∀ (L : List (Nat × Nat)) (i : Nat), allL admP L → i < L.length → admP (nthP L i)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, h, _ => h.1
  | _ :: L, i + 1, h, hi => adm_nth L i h.2 (Nat.lt_of_succ_lt_succ hi)

theorem euler_adm : ∀ L : List (Nat × Nat), eulerP L → allL admP L
  | [], h => h.elim
  | _ :: L, h => by
    cases h with
    | inl hs =>
      refine ⟨Or.inl hs.1, ?_⟩
      exact evens L hs.2
    | inr hs => exact ⟨Or.inr hs.1, euler_adm L hs.2⟩
where
  evens : ∀ L : List (Nat × Nat), allL evenE L → allL admP L
    | [], _ => trivial
    | _ :: L, h => ⟨Or.inr h.1, evens L h.2⟩

/-! ### The checker -/

def notIn : List Nat → Nat → Bool
  | [], _ => true
  | P :: Ps, q => !(Nat.beq (P + 1) q) && notIn Ps q

def lowB (Ps : List Nat) (B : Box) : Bool := Nat.blt (2 * pmL (skel Ps) (loL B)) (sgL (skel Ps) (loL B))

def upB (Ps : List Nat) (B : Box) : Bool := Nat.blt (uN (skel Ps) (modesOf Ps B)) (2 * uD (skel Ps) (modesOf Ps B))

def forcedB (Ps : List Nat) (B : Box) (i q : Nat) : Bool :=
  exactAt (nthB B i).2 (nthB B i).1 && Nat.blt i Ps.length && LibPrimeTest.isPrimeB q && !(Nat.beq q 2) &&
    Nat.beq (sg (nthN Ps i + 1) (nthB B i).1 % q) 0 && notIn Ps q

def emptyB (Ps : List Nat) (B : Box) (i : Nat) : Bool :=
  Nat.blt i Ps.length && match (nthB B i).2 with
    | none => false
    | some h => allBelow (fun e => Nat.blt e (nthB B i).1 || !admB (nthN Ps i) e) h

def checkC (Ps : List Nat) : Box → Cert → Bool
  | B, Cert.low => lowB Ps B
  | B, Cert.up => upB Ps B
  | B, Cert.forced i q => forcedB Ps B i q
  | B, Cert.empty i => emptyB Ps B i
  | B, Cert.split i v l r => Nat.blt i Ps.length && checkC Ps (setHi B i v) l && checkC Ps (setLo B i v) r

theorem notIn_false : ∀ (L : List (Nat × Nat)) (q : Nat), memQ L q → notIn (fstL L) q = false
  | [], _, h => h.elim
  | x :: L, q, h => by
    show (!(Nat.beq (x.1 + 1) q) && notIn (fstL L) q) = false
    cases h with
    | inl e => rw [← e, LibMod.beq_self]; rfl
    | inr h => rw [notIn_false L q h]; cases (!(Nat.beq (x.1 + 1) q)) <;> rfl

def Perf (L : List (Nat × Nat)) : Prop := LibDivFun.sig intR 1 (nval L) = 2 * ((nval L : Nat) : Int)

theorem low_sound (L : List (Nat × Nat)) (B : Box) (hp : primesP L) (hd : distinctP L) (hB : inB L B) (h : Perf L) (hc : lowB (fstL L) B = true) : False := by
  refine not_perfect_lower L (loL B) hp hd (low_of_inB L B hB) ?_ h
  rw [pm_skel, sg_skel]
  exact Nat.le_of_ble_eq_true hc

theorem up_sound (L : List (Nat × Nat)) (B : Box) (hp : primesP L) (hd : distinctP L) (hB : inB L B) (h : Perf L) (hc : upB (fstL L) B = true) : False := by
  refine not_perfect_upper L (modesOf (fstL L) B) hp hd (valid_modes L B hp hB) ?_ h
  rw [uN_skel, uD_skel]
  exact Nat.le_of_ble_eq_true hc

theorem forced_sound (L : List (Nat × Nat)) (B : Box) (hp : primesP L) (hd : distinctP L) (hB : inB L B) (h : Perf L) (i q : Nat) (hc : forcedB (fstL L) B i q = true) : False := by
  obtain ⟨h5, hn⟩ := and_split hc
  obtain ⟨h4, hm⟩ := and_split h5
  obtain ⟨h3, h2n⟩ := and_split h4
  obtain ⟨h2, hq⟩ := and_split h3
  obtain ⟨he, hi⟩ := and_split h2
  have hi' : i < L.length := by rw [← len_fst L]; exact Nat.le_of_ble_eq_true hi
  obtain ⟨hlo, hhi⟩ := inB_nth L B i hB hi'
  have ea := exact_eq he hlo hhi
  have hpi := prime_nth L i hp hi'
  have hqp := LibPrimeB.prime_of_isPrimeB hq
  have hq2 : q ≠ 2 := fun e => by rw [e] at h2n; exact Bool.noConfusion h2n
  obtain ⟨Sx, hSx⟩ := sig_nat (((nthP L i).1 + 1) ^ (nthP L i).2)
  have eS : Sx = sg ((nthP L i).1 + 1) (nthP L i).2 := sig_exact hpi hSx
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hqp.1
  have hmod : sg (nthN (fstL L) i + 1) (nthB B i).1 % q = 0 := Nat.eq_of_beq_eq_true hm
  rw [← nth_fst L i (by rw [len_fst]; exact hi'), ← ea] at hmod
  have hdv : q ∣ Sx := by
    rw [eS]; exact dvd_of_md_zero ((md_eq_mod hq0 _).trans hmod)
  have hmem := odd_prime_in L hp hd h (nthP L i) (entry_nth L i hi') Sx hSx hqp hq2 hdv
  rw [notIn_false L q hmem] at hn
  exact Bool.noConfusion hn

theorem empty_sound (L : List (Nat × Nat)) (B : Box) (ha : allL admP L) (hB : inB L B) (i : Nat) (hc : emptyB (fstL L) B i = true) : False := by
  obtain ⟨hi, hrest⟩ := and_split hc
  have hi' : i < L.length := by rw [← len_fst L]; exact Nat.le_of_ble_eq_true hi
  obtain ⟨hlo, hhi⟩ := inB_nth L B i hB hi'
  have hadm := adm_true (adm_nth L i ha hi')
  rw [nth_fst L i (by rw [len_fst]; exact hi')] at hadm
  revert hrest hhi
  cases (nthB B i).2 with
  | none => intro hr; exact Bool.noConfusion hr
  | some hh =>
    intro hr hle
    have hf := allBelow_spec _ hh hr (nthP L i).2 hle
    have hlt : Nat.blt (nthP L i).2 (nthB B i).1 = false := by
      cases hb : Nat.blt (nthP L i).2 (nthB B i).1 with
      | false => rfl
      | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hb) hlo) (Nat.lt_irrefl _)
    rw [hlt, hadm] at hf
    exact Bool.noConfusion hf

/-- **Soundness of the certificate checker.** -/
theorem check_sound (L : List (Nat × Nat)) (hp : primesP L) (hd : distinctP L) (ha : allL admP L) (h : Perf L) :
    ∀ (c : Cert) (B : Box), checkC (fstL L) B c = true → inB L B → False := by
  intro c
  induction c with
  | low => intro B hc hB; exact low_sound L B hp hd hB h hc
  | up => intro B hc hB; exact up_sound L B hp hd hB h hc
  | forced i q => intro B hc hB; exact forced_sound L B hp hd hB h i q hc
  | empty i => intro B hc hB; exact empty_sound L B ha hB i hc
  | split i v l r ihl ihr =>
    intro B hc hB
    obtain ⟨h1, hr⟩ := and_split hc
    obtain ⟨hi, hl⟩ := and_split h1
    have hi' : i < L.length := by rw [← len_fst L]; exact Nat.le_of_ble_eq_true hi
    cases Nat.lt_or_ge v (nthP L i).2 with
    | inl hv => exact ihr _ hr (setLo_in L B i v hB hi' hv)
    | inr hv => exact ihl _ hl (setHi_in L B i v hB hi' hv)

def box0 : List Nat → Box
  | [] => []
  | _ :: Ps => (1, none) :: box0 Ps

theorem in_box0 : ∀ L : List (Nat × Nat), posE L → inB L (box0 (fstL L))
  | [], _ => trivial
  | _ :: L, h => ⟨h.1, trivial, in_box0 L h.2⟩

/-- **An odd number with these primes (exponents ≥ 1) is not perfect, by one certificate check.** -/
theorem not_perfect_box (L : List (Nat × Nat)) (Ps : List Nat) (c : Cert) (hF : fstL L = Ps)
    (hc : checkC Ps (box0 Ps) c = true)
    (hp : primesP L) (hd : distinctP L) (ho : oddsP L) (hpos : posE L) : ¬ Perf L := fun h => by
  rw [← hF] at hc
  exact check_sound L hp hd (euler_adm L (euler_form L hp hd ho h)) h c _ hc (in_box0 L hpos)

/-! ### Tests -/

/-- 3^a 5^b 17^c 19^d is never perfect. -/
theorem test_3_5_17_19 (a b c d : Nat) (hpos : posE [(2, a), (4, b), (16, c), (18, d)]) :
    ¬ Perf [(2, a), (4, b), (16, c), (18, d)] :=
  not_perfect_box _ [2, 4, 16, 18] (Cert.split 0 1 (Cert.empty 0) (Cert.split 3 1 (Cert.empty 3) (Cert.split 1 1 (Cert.split 2 1 (Cert.split 0 2 (Cert.forced 0 13) (Cert.split 0 3 (Cert.empty 0) Cert.low)) (Cert.split 0 2 (Cert.forced 0 13) (Cert.split 0 3 (Cert.empty 0) Cert.low))) Cert.low))) rfl (by decide)
    ⟨LibASigOrdPar.p3, LibAPerfDvd.p5, LibAOddPerfect371117.p17, LibAPerfDvd.p19, trivial⟩
    (LibAOddPerfectNo3.chain_distinct _ ⟨(by decide : 2 < 4), (by decide : 4 < 16), (by decide : 16 < 18), trivial⟩)
    ⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨8, rfl⟩, ⟨9, rfl⟩, trivial⟩ hpos

end LibABoxCheck

#print axioms LibABoxCheck.valid_modes
#print axioms LibABoxCheck.adm_true
#print axioms LibABoxCheck.forced_sound
#print axioms LibABoxCheck.empty_sound
#print axioms LibABoxCheck.check_sound
#print axioms LibABoxCheck.not_perfect_box
#print axioms LibABoxCheck.test_3_5_17_19

#print axioms LibABoxCheck.pm_skel
#print axioms LibABoxCheck.sg_skel
#print axioms LibABoxCheck.uN_skel
#print axioms LibABoxCheck.uD_skel
#print axioms LibABoxCheck.low_of_inB
#print axioms LibABoxCheck.exact_eq
#print axioms LibABoxCheck.len_fst
#print axioms LibABoxCheck.inB_nth
#print axioms LibABoxCheck.entry_nth
#print axioms LibABoxCheck.prime_nth
#print axioms LibABoxCheck.setHi_in
#print axioms LibABoxCheck.setLo_in
#print axioms LibABoxCheck.mod_lin
#print axioms LibABoxCheck.adm_nth
#print axioms LibABoxCheck.euler_adm
#print axioms LibABoxCheck.notIn_false
#print axioms LibABoxCheck.low_sound
#print axioms LibABoxCheck.up_sound
#print axioms LibABoxCheck.in_box0
