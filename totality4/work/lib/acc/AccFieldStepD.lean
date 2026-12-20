/-
  lib/acc/AccFieldStepD.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, connection C2a): the finite-field
  steps as functions. The tower steps (LibASStep.as_step, LibKumTower.kum_step, LibFixFD.fix_fd) are stated with ∃,
  which cannot be read as data; their only choice is one element c, found here by search in the element list.
    findL P d l    the first element of l with P (d if none); findL_spec
    ofEx           finite-field data with given ring, equality, element list, p1, e from a proof that some data with these
                   parts exists (the Prop fields are transported)
    asC, asC_spec  an element of nonzero trace;  asD F : FFData (TP R F.p1), |U′| + 1 = (|U| + 1)^p   (as_size)
    kumC, kumC_spec  c ≠ 0 with c^m ≠ 1;  kumD F N … : FFData (TP R N), |U′| + 1 = (|U| + 1)^(N+1)   (kum_size)
    fixD G n …     the subfield {x | x^(p^n) = x} of size exactly p^n   (fix_size)
  All p1 are preserved by rfl. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FixFD
import lib.acc.AccFactorD

namespace LibAccFieldStepD
open DetChain LibRing LibTPoly LibKumRing LibKumFrob LibKumNorm LibMonicQuot LibASRing LibQMono LibASFrob LibASFixed
  LibASNorm LibASTrace LibKumUnits LibKumTower LibKumField LibKumNonres LibKumTowerList LibFixSub LibFixFD LibASStep LibDist

section Find
variable {R : Type}

/-- the first element with P (d if none). -/
def findL (P : R → Bool) (d : R) : List R → R
  | [] => d
  | a :: l => match P a with
    | true => a
    | false => findL P d l

theorem findL_spec (P : R → Bool) (d : R) : ∀ l : List R, ∀ c, c ∈ l → P c = true → P (findL P d l) = true
  | [], _, h, _ => nomatch h
  | a :: l, c, h, hc => by
    show P (match P a with | true => a | false => findL P d l) = true
    cases ha : P a with
    | true => exact ha
    | false =>
      cases h with
      | head => rw [ha] at hc; exact Bool.noConfusion hc
      | tail _ h' => exact findL_spec P d l c h' hc

end Find

section OfEx
variable {T : Type} (K : CRing T) (d : DecidableEq T) (els : List T) (p1 e : Nat)
  (hex : ∃ G : FFData T, G.K = K ∧ G.dec = d ∧ G.els = els ∧ G.p1 = p1 ∧ G.e = e)

include hex in
theorem ox_comp : ∀ a, a ∈ els := by obtain ⟨G, _, _, hl, _, _⟩ := hex; rw [← hl]; exact G.comp
include hex in
theorem ox_dist : LibPoly.Dist els := by obtain ⟨G, _, _, hl, _, _⟩ := hex; rw [← hl]; exact G.dist
include hex in
theorem ox_nozd : NoZD K := by obtain ⟨G, hK, _, _, _, _⟩ := hex; rw [← hK]; exact G.nozd
include hex in
theorem ox_one : K.one ≠ K.zero := by obtain ⟨G, hK, _, _, _, _⟩ := hex; rw [← hK]; exact G.one_ne
include hex in
theorem ox_fer : ∀ x, x ∈ erase d K.zero els → pw K x (erase d K.zero els).length = K.one := by
  obtain ⟨G, hK, hd, hl, _, _⟩ := hex; rw [← hK, ← hd, ← hl]; exact G.fer
include hex in
theorem ox_hp : LibZp.Prime1 p1 := by obtain ⟨G, _, _, _, hp, _⟩ := hex; rw [← hp]; exact G.hp
include hex in
theorem ox_hch : castN K (p1 + 1) = K.zero := by obtain ⟨G, hK, _, _, hp, _⟩ := hex; rw [← hK, ← hp]; exact G.hch
include hex in
theorem ox_hQ : (erase d K.zero els).length + 1 = (p1 + 1) ^ e := by
  obtain ⟨G, hK, hd, hl, hp, he⟩ := hex; rw [← hK, ← hd, ← hl, ← hp, ← he]; exact G.hQ

/-- finite-field data from a proof that such data exists. -/
def ofEx : FFData T :=
  FFData.mk K d els (ox_comp K d els p1 e hex) (ox_dist K d els p1 e hex) (ox_nozd K d els p1 e hex) (ox_one K d els p1 e hex)
    (ox_fer K d els p1 e hex) p1 (ox_hp K d els p1 e hex) (ox_hch K d els p1 e hex) e (ox_hQ K d els p1 e hex)

end OfEx

section Steps
variable {R : Type}

theorem p1_pos (F : FFData R) : 1 ≤ F.p1 := by
  cases h : F.p1 with
  | zero =>
    have hc := F.hch
    rw [h] at hc
    exact absurd (show F.K.one = F.K.zero by rw [show F.K.one = F.K.add F.K.one F.K.zero by lib_ring]; exact hc) F.one_ne
  | succ q => exact Nat.succ_le_succ (Nat.zero_le q)

theorem e_pos (F : FFData R) : 1 ≤ F.e := by
  have hU1 : 1 ≤ (erase F.dec F.K.zero F.els).length :=
    len_pos (mem_erase F.dec F.K.zero F.one_ne (F.comp F.K.one))
  cases h : F.e with
  | zero =>
    have hq := F.hQ
    rw [h] at hq
    exact absurd (Nat.le_of_succ_le_succ (show (erase F.dec F.K.zero F.els).length + 1 ≤ 0 + 1 from Nat.le_of_eq hq))
      (fun h0 => absurd (Nat.le_trans hU1 h0) (Nat.not_succ_le_zero 0))
  | succ q => exact Nat.succ_le_succ (Nat.zero_le q)

/-- nonzero trace, as a Bool. -/
def asP (F : FFData R) (c : R) : Bool :=
  match F.dec (trc F.K F.p1 c F.e) F.K.zero with
  | isTrue _ => false
  | isFalse _ => true

theorem asP_of (F : FFData R) (c : R) (h : trc F.K F.p1 c F.e ≠ F.K.zero) : asP F c = true := by
  show (match F.dec (trc F.K F.p1 c F.e) F.K.zero with | isTrue _ => false | isFalse _ => true) = true
  cases F.dec (trc F.K F.p1 c F.e) F.K.zero with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

theorem of_asP (F : FFData R) (c : R) (h : asP F c = true) : trc F.K F.p1 c F.e ≠ F.K.zero := by
  have h' : (match F.dec (trc F.K F.p1 c F.e) F.K.zero with | isTrue _ => false | isFalse _ => true) = true := h
  cases hd : F.dec (trc F.K F.p1 c F.e) F.K.zero with
  | isTrue _ => rw [hd] at h'; exact Bool.noConfusion h'
  | isFalse hn => exact hn

/-- the element of nonzero trace used by the Artin–Schreier step. -/
def asC (F : FFData R) : R := findL (asP F) F.K.zero F.els

theorem asC_spec (F : FFData R) : trc F.K F.p1 (asC F) F.e ≠ F.K.zero := by
  obtain ⟨e1, he1⟩ := ex_succ F.e (e_pos F)
  have hlen : F.els.length = (F.p1 + 1) ^ (e1 + 1) := by rw [← len_units F, ← he1]; exact F.hQ
  obtain ⟨c, hc⟩ := trc_ex F.K F.p1 F.dec F.nozd F.one_ne F.hp F.hch (p1_pos F) F.els F.dist e1 hlen
  rw [← he1] at hc
  exact of_asP F _ (findL_spec (asP F) F.K.zero F.els c (F.comp c) (asP_of F c hc))

/-- the Artin–Schreier step with c = asC F. -/
theorem as_ex (F : FFData R) :
    ∃ G : FFData (TP R F.p1), G.K = asR F.K F.p1 (asC F) (p1_pos F) ∧ G.dec = @decTP R F.dec F.p1 ∧
      G.els = allTP F.els F.p1 ∧ G.p1 = F.p1 ∧ G.e = F.e * (F.p1 + 1) ∧
      (erase (@decTP R F.dec F.p1) (asR F.K F.p1 (asC F) (p1_pos F)).zero (allTP F.els F.p1)).length + 1 =
        ((erase F.dec F.K.zero F.els).length + 1) ^ (F.p1 + 1) := by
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
  let c := asC F
  have hc : trc K p1 c (e1 + 1) ≠ K.zero := by have h := asC_spec F; rw [he1] at h; exact h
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
  refine ⟨FFData.mk K' d' els' (mem_allTP F.comp p1) (dist_allTP F.dist p1) hz hone (fun x hx => ?_) p1 F.hp hch' (F.e * (p1 + 1)) hQ', rfl, rfl, rfl, rfl, rfl, hlen'⟩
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


/-- the Artin–Schreier step as a function. -/
def asD (F : FFData R) : FFData (TP R F.p1) :=
  ofEx (asR F.K F.p1 (asC F) (p1_pos F)) (@decTP R F.dec F.p1) (allTP F.els F.p1) F.p1 (F.e * (F.p1 + 1))
    (match as_ex F with | ⟨G, h1, h2, h3, h4, h5, _⟩ => ⟨G, h1, h2, h3, h4, h5⟩)

theorem as_p1 (F : FFData R) : (asD F).p1 = F.p1 := rfl

theorem as_size (F : FFData R) : usz (asD F) + 1 = (usz F + 1) ^ (F.p1 + 1) :=
  match as_ex F with | ⟨_, _, _, _, _, _, h⟩ => h

/-- c^m ≠ 1, as a Bool. -/
def kumP2 (F : FFData R) (m : Nat) (c : R) : Bool :=
  match F.dec (pw F.K c m) F.K.one with
  | isTrue _ => false
  | isFalse _ => true

/-- c ≠ 0 with c^m ≠ 1, as a Bool. -/
def kumP (F : FFData R) (m : Nat) (c : R) : Bool :=
  match F.dec c F.K.zero with
  | isTrue _ => false
  | isFalse _ => kumP2 F m c

theorem kumP_of (F : FFData R) (m : Nat) (c : R) (h0 : c ≠ F.K.zero) (h1 : pw F.K c m ≠ F.K.one) : kumP F m c = true := by
  show (match F.dec c F.K.zero with | isTrue _ => false | isFalse _ => kumP2 F m c) = true
  cases F.dec c F.K.zero with
  | isTrue h' => exact absurd h' h0
  | isFalse _ =>
    show (match F.dec (pw F.K c m) F.K.one with | isTrue _ => false | isFalse _ => true) = true
    cases F.dec (pw F.K c m) F.K.one with
    | isTrue h' => exact absurd h' h1
    | isFalse _ => rfl

theorem of_kumP (F : FFData R) (m : Nat) (c : R) (h : kumP F m c = true) : c ≠ F.K.zero ∧ pw F.K c m ≠ F.K.one := by
  have h' : (match F.dec c F.K.zero with | isTrue _ => false | isFalse _ => kumP2 F m c) = true := h
  cases hd : F.dec c F.K.zero with
  | isTrue _ => rw [hd] at h'; exact Bool.noConfusion h'
  | isFalse hn =>
    rw [hd] at h'
    have h2 : (match F.dec (pw F.K c m) F.K.one with | isTrue _ => false | isFalse _ => true) = true := h'
    cases hd2 : F.dec (pw F.K c m) F.K.one with
    | isTrue _ => rw [hd2] at h2; exact Bool.noConfusion h2
    | isFalse hn2 => exact ⟨hn, hn2⟩

/-- the Kummer element. -/
def kumC (F : FFData R) (m : Nat) : R := findL (kumP F m) F.K.zero F.els

theorem kumC_spec (F : FFData R) (N : Nat) (hN : 1 ≤ N) (m : Nat) (hUm : (erase F.dec F.K.zero F.els).length = (N + 1) * m) :
    kumC F m ≠ F.K.zero ∧ pw F.K (kumC F m) m ≠ F.K.one := by
  letI : DecidableEq R := F.dec
  have hall : ∀ x, x ≠ F.K.zero → x ∈ erase F.dec F.K.zero F.els := fun x hx => mem_erase F.dec F.K.zero hx (F.comp x)
  obtain ⟨g, hgU, hg⟩ := LibPrimRoot.prim_root F.K F.nozd F.one_ne _ (dist_erase F.dec F.K.zero F.dist) hall F.fer
  have hm : 0 < m := by
    cases m with
    | zero =>
      have hl : (erase F.dec F.K.zero F.els).length = 0 := by rw [hUm]; rfl
      have := LibPrimRoot.len_pos F.K F.one_ne _ hall
      rw [hl] at this; exact absurd this (Nat.lt_irrefl 0)
    | succ m => exact Nat.zero_lt_succ m
  rw [hUm] at hg
  have hw1 := nonres_of_prim F.K g (N + 1) m (Nat.succ_le_succ hN) hm hg
  have hg0 : g ≠ F.K.zero := fun e0 => by
    have h1 := F.fer g hgU
    obtain ⟨L, hl⟩ := len_succ hgU
    rw [e0, hl] at h1
    exact F.one_ne (by rw [← h1]; show F.K.mul (pw F.K F.K.zero L) F.K.zero = F.K.zero; generalize pw F.K F.K.zero L = z; lib_ring)
  exact of_kumP F m _ (findL_spec (kumP F m) F.K.zero F.els g (F.comp g) (kumP_of F m g hg0 hw1))

/-- the Kummer step with c = kumC F m. -/
theorem kum_ex (F : FFData R) (N : Nat) (hN : 1 ≤ N) (hr : LibZp.Prime1 N) (m : Nat)
    (hUm : (erase F.dec F.K.zero F.els).length = (N + 1) * m) :
    ∃ G : FFData (TP R N), G.K = kumR F.K N (kumC F m) ∧ G.dec = @decTP R F.dec N ∧
      G.els = allTP F.els N ∧ G.p1 = F.p1 ∧ G.e = F.e * (N + 1) ∧
      (erase (@decTP R F.dec N) (kumR F.K N (kumC F m)).zero (allTP F.els N)).length + 1 =
        ((erase F.dec F.K.zero F.els).length + 1) ^ (N + 1) := by
  letI : DecidableEq R := F.dec
  have hall : ∀ x, x ≠ F.K.zero → x ∈ erase F.dec F.K.zero F.els := fun x hx => mem_erase F.dec F.K.zero hx (F.comp x)
  obtain ⟨hc0, hw1⟩ := kumC_spec F N hN m hUm
  obtain ⟨hz, _, hf, hc⟩ := kum_field F.K F.nozd (inv_of_fermat F.K _ hall F.fer) N hN hr F.p1 F.hp F.hch F.e
    ((erase F.dec F.K.zero F.els).length + 1) m F.hQ (by rw [hUm]; lib_nat) (fermat_all F.K _ hall F.fer) (kumC F m) hc0 hw1
  let c := kumC F m
  let K' := kumR F.K N c
  let d' : DecidableEq (TP R N) := decTP N
  let els' := allTP F.els N
  have hlen : (erase d' K'.zero els').length + 1 = ((erase F.dec F.K.zero F.els).length + 1) ^ (N + 1) := by
    rw [← len_eq, len_erase d' K'.zero (mem_allTP F.comp N _) (dist_allTP F.dist N), len_allTP, len_eq, len_units F]
  have hone : K'.one ≠ K'.zero := fun h => F.one_ne (by
    have e1 := congrArg (fun z => coeff F.K N z 0) h
    have a1 : coeff F.K N K'.one 0 = F.K.one := coeff_build F.K N _ 0 (Nat.zero_le N)
    have a0 : coeff F.K N K'.zero 0 = F.K.zero := coeff_build F.K N _ 0 (Nat.zero_le N)
    exact a1.symm.trans (e1.trans a0))
  have hQ' : (erase d' K'.zero els').length + 1 = (F.p1 + 1) ^ (F.e * (N + 1)) := by rw [hlen, F.hQ, pow_pow]
  refine ⟨FFData.mk K' d' els' (mem_allTP F.comp N) (dist_allTP F.dist N) hz hone (fun x hx => ?_) F.p1 F.hp hc (F.e * (N + 1)) hQ', rfl, rfl, rfl, rfl, rfl, hlen⟩
  have hx0 := ne_of_mem_erase d' K'.zero hx
  have hfx := hf x
  rw [← hlen] at hfx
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


/-- the Kummer step as a function. -/
def kumD (F : FFData R) (N : Nat) (hN : 1 ≤ N) (hr : LibZp.Prime1 N) (m : Nat)
    (hUm : (erase F.dec F.K.zero F.els).length = (N + 1) * m) : FFData (TP R N) :=
  ofEx (kumR F.K N (kumC F m)) (@decTP R F.dec N) (allTP F.els N) F.p1 (F.e * (N + 1))
    (match kum_ex F N hN hr m hUm with | ⟨G, h1, h2, h3, h4, h5, _⟩ => ⟨G, h1, h2, h3, h4, h5⟩)

theorem kum_p1 (F : FFData R) (N : Nat) (hN : 1 ≤ N) (hr : LibZp.Prime1 N) (m : Nat)
    (hUm : (erase F.dec F.K.zero F.els).length = (N + 1) * m) : (kumD F N hN hr m hUm).p1 = F.p1 := rfl

theorem kum_size (F : FFData R) (N : Nat) (hN : 1 ≤ N) (hr : LibZp.Prime1 N) (m : Nat)
    (hUm : (erase F.dec F.K.zero F.els).length = (N + 1) * m) : usz (kumD F N hN hr m hUm) + 1 = (usz F + 1) ^ (N + 1) :=
  match kum_ex F N hN hr m hUm with | ⟨_, _, _, _, _, _, h⟩ => h

/-- the Frobenius-fixed predicate. -/
def fixP (G : FFData R) (n : Nat) (x : R) : Prop := pw G.K x ((G.p1 + 1) ^ n) = x

def fixL (G : FFData R) (n : Nat) : List R :=
  filt (fun x => @decide (pw G.K x ((G.p1 + 1) ^ n) = x) (G.dec _ _)) G.els

theorem fix_hfl (G : FFData R) (n : Nat) : ∀ x, x ∈ fixL G n → fixP G n x :=
  fun _ hx => @of_decide_eq_true _ (G.dec _ _) (mem_filt hx).2

end Steps

/-- the fixed subfield, with its data named. -/
theorem fix_ex {R : Type} (G : FFData R) (n D k : Nat) (hn : 1 ≤ n) (hD : usz G + 1 = (G.p1 + 1) ^ D) (hDk : D = n * k) :
    ∃ H : FFData (Fix G.K G.p1 n), H.K = fixR G.K G.p1 G.hp G.hch n ∧ H.dec = subDec (fixP G n) G.dec ∧
      H.els = attachL (fixP G n) (fixL G n) (fix_hfl G n) ∧ H.p1 = G.p1 ∧ H.e = n ∧
      (erase (subDec (fixP G n) G.dec) (fixR G.K G.p1 G.hp G.hch n).zero (attachL (fixP G n) (fixL G n) (fix_hfl G n))).length + 1
        = (G.p1 + 1) ^ n := by
  letI : DecidableEq R := G.dec
  let Q := (G.p1 + 1) ^ n
  let P : R → Prop := fun x => pw G.K x Q = x
  let fl := filt (fun x => @decide (pw G.K x Q = x) (G.dec _ _)) G.els
  have hfl : ∀ x, x ∈ fl → P x := fun x hx => of_decide_eq_true (mem_filt hx).2
  let K' := fixR G.K G.p1 G.hp G.hch n
  let d' : DecidableEq (Fix G.K G.p1 n) := subDec P G.dec
  let els' : List (Fix G.K G.p1 n) := attachL P fl hfl
  have hcomp : ∀ s, s ∈ els' := fun s =>
    mem_attach P s fl hfl (filt_mem (G.comp s.1) (decide_eq_true s.2))
  have hdist : LibPoly.Dist els' := dist_attach P fl hfl (dist_filt _ G.dist)
  have hcount : fl.length = Q := LibFixCount.fix_count G n D k hn hD hDk
  have hlen : (erase d' K'.zero els').length + 1 = Q := by
    rw [← len_eq, len_erase d' K'.zero (hcomp _) hdist, len_eq]; exact (len_attach P fl hfl).trans hcount
  have hN1 : 1 ≤ G.p1 := by
    cases h : G.p1 with
    | zero =>
      have hc := G.hch
      rw [h] at hc
      exact absurd (show G.K.one = G.K.zero by rw [show G.K.one = G.K.add G.K.one G.K.zero by lib_ring]; exact hc) G.one_ne
    | succ q => exact Nat.succ_le_succ (Nat.zero_le q)
  obtain ⟨n1, hn1⟩ := LibASStep.ex_succ n hn
  have hQ2 : 2 ≤ Q := by show 2 ≤ (G.p1 + 1) ^ n; rw [hn1]; exact LibASTrace.two_le_pow G.p1 hN1 n1
  obtain ⟨e', he'⟩ := LibASStep.ex_two Q hQ2
  have hU : (erase d' K'.zero els').length = e' + 1 := Nat.succ.inj (by show (erase d' K'.zero els').length + 1 = e' + 1 + 1; rw [hlen, he'])
  refine ⟨FFData.mk K' d' els' hcomp hdist (fix_nozd G.K G.p1 G.hp G.hch G.nozd n)
    (fun h => G.one_ne (congrArg Subtype.val h)) (fun x hx => ?_) G.p1 G.hp (fix_char G.K G.p1 G.hp G.hch n) n hlen, rfl, rfl, rfl, rfl, rfl, hlen⟩
  have hx0 : x ≠ K'.zero := ne_of_mem_erase d' K'.zero hx
  have hx0' : x.1 ≠ G.K.zero := fun h => hx0 (Subtype.ext h)
  rw [hU]
  apply Subtype.ext
  rw [val_pw]
  have hxQ : pw G.K x.1 ((e' + 1) + 1) = x.1 := by rw [show e' + 1 + 1 = e' + 2 from rfl, ← he']; exact x.2
  exact LibResSymInt.prime_fer G.K G.nozd (e' + 1) x.1 hx0' hxQ
/-- the fixed subfield as a function. -/
def fixD {R : Type} (G : FFData R) (n D k : Nat) (hn : 1 ≤ n) (hD : usz G + 1 = (G.p1 + 1) ^ D) (hDk : D = n * k) :
    FFData (Fix G.K G.p1 n) :=
  ofEx (fixR G.K G.p1 G.hp G.hch n) (subDec (fixP G n) G.dec) (attachL (fixP G n) (fixL G n) (fix_hfl G n)) G.p1 n
    (match fix_ex G n D k hn hD hDk with | ⟨H, h1, h2, h3, h4, h5, _⟩ => ⟨H, h1, h2, h3, h4, h5⟩)

theorem fix_p1 {R : Type} (G : FFData R) (n D k : Nat) (hn : 1 ≤ n) (hD : usz G + 1 = (G.p1 + 1) ^ D) (hDk : D = n * k) :
    (fixD G n D k hn hD hDk).p1 = G.p1 := rfl

theorem fix_size {R : Type} (G : FFData R) (n D k : Nat) (hn : 1 ≤ n) (hD : usz G + 1 = (G.p1 + 1) ^ D) (hDk : D = n * k) :
    usz (fixD G n D k hn hD hDk) + 1 = (G.p1 + 1) ^ n :=
  match fix_ex G n D k hn hD hDk with | ⟨_, _, _, _, _, _, h⟩ => h

end LibAccFieldStepD

#print axioms LibAccFieldStepD.findL_spec
#print axioms LibAccFieldStepD.ox_comp
#print axioms LibAccFieldStepD.ox_dist
#print axioms LibAccFieldStepD.ox_nozd
#print axioms LibAccFieldStepD.ox_one
#print axioms LibAccFieldStepD.ox_fer
#print axioms LibAccFieldStepD.ox_hp
#print axioms LibAccFieldStepD.ox_hch
#print axioms LibAccFieldStepD.ox_hQ
#print axioms LibAccFieldStepD.p1_pos
#print axioms LibAccFieldStepD.e_pos
#print axioms LibAccFieldStepD.asP_of
#print axioms LibAccFieldStepD.of_asP
#print axioms LibAccFieldStepD.asC_spec
#print axioms LibAccFieldStepD.as_ex
#print axioms LibAccFieldStepD.as_p1
#print axioms LibAccFieldStepD.as_size
#print axioms LibAccFieldStepD.kumP_of
#print axioms LibAccFieldStepD.of_kumP
#print axioms LibAccFieldStepD.kumC_spec
#print axioms LibAccFieldStepD.kum_ex
#print axioms LibAccFieldStepD.kum_p1
#print axioms LibAccFieldStepD.kum_size
#print axioms LibAccFieldStepD.fix_hfl
#print axioms LibAccFieldStepD.fix_ex
#print axioms LibAccFieldStepD.fix_p1
#print axioms LibAccFieldStepD.fix_size
