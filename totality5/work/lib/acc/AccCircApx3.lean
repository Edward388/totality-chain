/-
  lib/acc/AccCircApx3.lean — T46 shared library (round 1460): the Razborov-Smolensky approximation over F_3 for
  circuits with OR, AND and MOD_3 gates, proved by counting (no probability). For every t >= 1 and every depth-d
  circuit c on n inputs there is an F_3 polynomial p (monomials of length n) of degree at most (2t)^d that agrees
  with c on all 0/1 inputs except at most s * 2^n / 2^t of them, s = number of OR/AND gates (circ_apx). Children are
  approximated first (kids_exist); at each OR/AND gate a tuple is chosen by averaging over the gate inputs that
  occur (AccOrCompose3.apx_list); errors add up (union bound, wrong_le); MOD_3 gates are exact.
    wrong, errC, gcost, sz, Good, Kids, sumW, kids_exist, kids_allVal, kids_err
    selZ, sum_sel, bad_bound, wrong_le, circ_apx
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCirc3

namespace LibAccCircApx3
open LibAccAnf LibAccAnf3 LibAccAnfGates LibAccAnfOr LibAccAnfMod3 LibAccAnfLit3 LibAccAnfDeg3 LibAccSubsetSum3 LibAccOrApx3
  LibAccOrApxPoly3 LibAccOrCompose3 LibAccCirc3

def wrong (p : List Tm) (f : List Bool → Bool) (x : List Bool) : Bool := !(eq3 (tv x p) (b3 (f x)))

def errC (n : Nat) (p : List Tm) (f : List Bool → Bool) : Nat := sumL (fun x => ind (wrong p f x)) (allV n)

def gcost : Gt → Nat
  | .orG => 1
  | .andG => 1
  | .modG => 0

def sz : (d : Nat) → Cir d → Nat
  | 0, _ => 0
  | d + 1, c => gcost c.1 + sumL (sz d) c.2

def Good (n t d : Nat) (c : Cir d) (p : List Tm) : Prop :=
  (∀ s, s ∈ p → s.2.length = n) ∧ (∀ s, s ∈ p → ones s.2 ≤ (t + t) ^ d) ∧ 2 ^ t * errC n p (ev n d c) ≤ sz d c * 2 ^ n

def Kids (n t d : Nat) : List (Cir d) → List (List Tm) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | c :: cs, p :: P => Good n t d c p ∧ Kids n t d cs P

def sumW (n d : Nat) (x : List Bool) : List (Cir d) → List (List Tm) → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | c :: cs, p :: P => ind (wrong p (ev n d c) x) + sumW n d x cs P

theorem eq3_refl (a : Z3) : eq3 a a = true := by cases a <;> rfl

theorem kids_exist (n t d : Nat) (h : ∀ c : Cir d, Exists fun p => Good n t d c p) :
    ∀ cs : List (Cir d), Exists fun P => Kids n t d cs P
  | [] => ⟨[], trivial⟩
  | c :: cs => by
    obtain ⟨p, hp⟩ := h c
    obtain ⟨P, hP⟩ := kids_exist n t d h cs
    exact ⟨p :: P, hp, hP⟩

theorem kids_len (n t d : Nat) : ∀ (cs : List (Cir d)) (P : List (List Tm)), Kids n t d cs P →
    ∀ p, p ∈ P → ∀ s, s ∈ p → s.2.length = n
  | [], [], _, _, h => absurd h List.not_mem_nil
  | [], _ :: _, hk, _, _ => False.elim hk
  | _ :: _, [], hk, _, _ => False.elim hk
  | _ :: cs, q :: P, hk, p, h => by
    cases h with
    | head => exact hk.1.1
    | tail _ h' => exact kids_len n t d cs P hk.2 p h'

theorem kids_deg (n t d : Nat) : ∀ (cs : List (Cir d)) (P : List (List Tm)), Kids n t d cs P →
    ∀ p, p ∈ P → ∀ s, s ∈ p → ones s.2 ≤ (t + t) ^ d
  | [], [], _, _, h => absurd h List.not_mem_nil
  | [], _ :: _, hk, _, _ => False.elim hk
  | _ :: _, [], hk, _, _ => False.elim hk
  | _ :: cs, q :: P, hk, p, h => by
    cases h with
    | head => exact hk.1.2.1
    | tail _ h' => exact kids_deg n t d cs P hk.2 p h'

theorem ind_zero (b : Bool) (h : ind b = 0) : b = false := by
  cases b with
  | false => rfl
  | true => exact Nat.noConfusion h

theorem wrong_false (p : List Tm) (f : List Bool → Bool) (x : List Bool) (h : wrong p f x = false) :
    tv x p = b3 (f x) := by
  have e : eq3 (tv x p) (b3 (f x)) = true := by
    revert h; unfold wrong; cases eq3 (tv x p) (b3 (f x)) <;> intro h
    · exact Bool.noConfusion h
    · rfl
  revert e; cases tv x p <;> cases f x <;> intro e <;> first | rfl | exact Bool.noConfusion e

theorem add_zero_l (a b : Nat) (h : a + b = 0) : a = 0 ∧ b = 0 := by
  cases a with
  | zero => exact ⟨rfl, by rw [Nat.zero_add] at h; exact h⟩
  | succ k => rw [Nat.succ_add] at h; exact Nat.noConfusion h

theorem kids_allVal (n t d : Nat) (x : List Bool) : ∀ (cs : List (Cir d)) (P : List (List Tm)), Kids n t d cs P →
    sumW n d x cs P = 0 → AllVal x P (mapE (fun k => ev n d k x) cs)
  | [], [], _, _ => trivial
  | [], _ :: _, hk, _ => False.elim hk
  | _ :: _, [], hk, _ => False.elim hk
  | c :: cs, p :: P, hk, h => by
    have h2 := add_zero_l _ _ h
    exact ⟨wrong_false p (ev n d c) x (ind_zero _ h2.1), kids_allVal n t d x cs P hk.2 h2.2⟩

theorem mul_add_le (w a b c e : Nat) (h1 : w * a ≤ c) (h2 : w * b ≤ e) : w * (a + b) ≤ c + e := by
  have e' : w * (a + b) = w * a + w * b := by generalize w = k; lib_nat
  rw [e']; exact Nat.add_le_add h1 h2

theorem kids_err (n t d : Nat) : ∀ (cs : List (Cir d)) (P : List (List Tm)), Kids n t d cs P →
    2 ^ t * sumL (fun x => sumW n d x cs P) (allV n) ≤ sumL (sz d) cs * 2 ^ n
  | [], [], _ => by
    show 2 ^ t * sumL (fun _ => 0) (allV n) ≤ sumL (sz d) [] * 2 ^ n
    rw [sumL_zero, Nat.mul_zero]; exact Nat.zero_le _
  | [], _ :: _, hk => False.elim hk
  | _ :: _, [], hk => False.elim hk
  | c :: cs, p :: P, hk => by
    show 2 ^ t * sumL (fun x => ind (wrong p (ev n d c) x) + sumW n d x cs P) (allV n) ≤ (sz d c + sumL (sz d) cs) * 2 ^ n
    rw [sumL_add]
    have e : (sz d c + sumL (sz d) cs) * 2 ^ n = sz d c * 2 ^ n + sumL (sz d) cs * 2 ^ n := by
      generalize sz d c = a; generalize sumL (sz d) cs = b; generalize 2 ^ n = w; lib_nat
    rw [e]
    exact mul_add_le _ _ _ _ _ hk.1.2.2 (kids_err n t d cs P hk.2)

def pick (b : Bool) (w : List Bool) (rest : List (List Bool)) : List (List Bool) :=
  match b with
  | true => w :: rest
  | false => rest

def selZ (z : List Bool → List Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | x :: X => pick (orL (z x)) (z x) (selZ z X)

theorem sum_sel (z : List Bool → List Bool) (Rs : List (List Bool)) : ∀ X : List (List Bool),
    sumL (fun x => ind (allZ Rs (z x) && orL (z x))) X = sumL (fun w => ind (allZ Rs w)) (selZ z X)
  | [] => rfl
  | x :: X => by
    show ind (allZ Rs (z x) && orL (z x)) + _ = sumL _ (pick (orL (z x)) (z x) (selZ z X))
    rw [sum_sel z Rs X]
    generalize orL (z x) = b
    cases b with
    | true => show ind (allZ Rs (z x) && true) + _ = ind (allZ Rs (z x)) + _; cases allZ Rs (z x) <;> rfl
    | false => show ind (allZ Rs (z x) && false) + _ = _; cases allZ Rs (z x) <;> exact Nat.zero_add _

theorem len_selZ (z : List Bool → List Bool) : ∀ X : List (List Bool), (selZ z X).length ≤ X.length
  | [] => Nat.le_refl 0
  | x :: X => by
    show (pick (orL (z x)) (z x) (selZ z X)).length ≤ X.length + 1
    generalize orL (z x) = b
    cases b with
    | true => exact Nat.succ_le_succ (len_selZ z X)
    | false => exact Nat.le_succ_of_le (len_selZ z X)

theorem mem_selZ (z : List Bool → List Bool) (m : Nat) (hz : ∀ x, (z x).length = m) : ∀ X : List (List Bool),
    ∀ w, w ∈ selZ z X → w.length = m ∧ orL w = true
  | [], _, h => absurd h List.not_mem_nil
  | x :: X, w, h => by
    have h' : w ∈ pick (orL (z x)) (z x) (selZ z X) := h
    cases hb : orL (z x) with
    | true =>
      rw [hb] at h'
      cases h' with
      | head => exact ⟨hz x, hb⟩
      | tail _ h'' => exact mem_selZ z m hz X w h''
    | false =>
      rw [hb] at h'
      exact mem_selZ z m hz X w h'

theorem sumL_false {α : Type} : ∀ A : List α, sumL (fun _ => ind false) A = 0
  | [] => rfl
  | _ :: A => by show 0 + _ = 0; rw [sumL_false A]

def zG : Gt → List Bool → List Bool
  | .andG, y => nots y
  | .orG, y => y
  | .modG, y => y

/-- **a tuple for one gate whose bad inputs are at most 2^n / 2^t (none for MOD_3).** -/
theorem bad_bound (n m t : Nat) (g : Gt) (Y : List Bool → List Bool) (hY : ∀ x, (Y x).length = m) :
    Exists fun Rs => Rs ∈ tuples m t ∧ 2 ^ t * sumL (fun x => ind (badG g Rs (Y x))) (allV n) ≤ gcost g * 2 ^ n := by
  cases g with
  | modG =>
    obtain ⟨Rs, hRs, _⟩ := apx_list m t [] (fun _ h => absurd h List.not_mem_nil)
    exact ⟨Rs, hRs, by
      show 2 ^ t * sumL (fun _ => ind false) (allV n) ≤ 0 * 2 ^ n
      rw [sumL_false]; exact Nat.zero_le _⟩
  | orG =>
    obtain ⟨Rs, hRs, hb⟩ := apx_list m t (selZ Y (allV n)) (mem_selZ Y m hY (allV n))
    refine ⟨Rs, hRs, ?_⟩
    show 2 ^ t * sumL (fun x => ind (allZ Rs (Y x) && orL (Y x))) (allV n) ≤ 1 * 2 ^ n
    rw [sum_sel, Nat.one_mul, ← len_allV n]
    exact Nat.le_trans hb (len_selZ Y (allV n))
  | andG =>
    have hY' : ∀ x, (nots (Y x)).length = m := fun x => (len_nots _).trans (hY x)
    obtain ⟨Rs, hRs, hb⟩ := apx_list m t (selZ (fun x => nots (Y x)) (allV n)) (mem_selZ _ m hY' (allV n))
    refine ⟨Rs, hRs, ?_⟩
    show 2 ^ t * sumL (fun x => ind (allZ Rs (nots (Y x)) && orL (nots (Y x)))) (allV n) ≤ 1 * 2 ^ n
    rw [sum_sel (fun x => nots (Y x)), Nat.one_mul, ← len_allV n]
    exact Nat.le_trans hb (len_selZ _ (allV n))

theorem ind_le_one (b : Bool) : ind b ≤ 1 := by cases b <;> decide

theorem len_mapE {α : Type} (f : α → Bool) : ∀ A : List α, (mapE f A).length = A.length
  | [] => rfl
  | _ :: A => congrArg Nat.succ (len_mapE f A)

theorem sumL_le_mem {α : Type} (f g : α → Nat) : ∀ A : List α, (∀ a, a ∈ A → f a ≤ g a) → sumL f A ≤ sumL g A
  | [], _ => Nat.le_refl 0
  | a :: A, h => Nat.add_le_add (h a (List.Mem.head A)) (sumL_le_mem f g A (fun b hb => h b (List.Mem.tail a hb)))

/-- **union bound at one input.** -/
theorem wrong_le (n t d : Nat) (g : Gt) (cs : List (Cir d)) (P : List (List Tm)) (hk : Kids n t d cs P)
    (Rs : List (List Bool)) (hR : ∀ R, R ∈ Rs → R.length = cs.length) (x : List Bool) (hx : x.length = n) :
    ind (wrong (gateP n g P Rs) (fun x => gateV g (mapE (fun k => ev n d k x) cs)) x) ≤
      sumW n d x cs P + ind (badG g Rs (mapE (fun k => ev n d k x) cs)) := by
  cases hs : sumW n d x cs P with
  | succ k => exact Nat.le_trans (ind_le_one _) (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_add_right _ _))
  | zero =>
    rw [Nat.zero_add]
    cases hb : badG g Rs (mapE (fun k => ev n d k x) cs) with
    | true => exact ind_le_one _
    | false =>
      have hv := kids_allVal n t d x cs P hk hs
      have hP : ∀ p, p ∈ P → ∀ s, s ∈ p → s.2.length = x.length := fun p hp s hs' =>
        (kids_len n t d cs P hk p hp s hs').trans hx.symm
      have hR' : ∀ R, R ∈ Rs → R.length = (mapE (fun k => ev n d k x) cs).length := fun R h =>
        (hR R h).trans (len_mapE _ cs).symm
      have e := gate_ok x g P hP _ hv Rs hR' hb
      rw [hx] at e
      show ind (!(eq3 (tv x (gateP n g P Rs)) (b3 (gateV g (mapE (fun k => ev n d k x) cs))))) ≤ 0
      rw [e, eq3_refl]
      exact Nat.le_refl 0

theorem deg_mul (D t : Nat) (ht : 1 ≤ t) : D + D ≤ D * (t + t) := by
  have e : D + D = D * 2 := by generalize D = k; lib_nat
  rw [e]
  exact Nat.mul_le_mul (Nat.le_refl D) (Nat.add_le_add ht ht)

theorem lit_ok (n : Nat) (c : Nat × Bool) (x : List Bool) (hl : x.length = n) :
    ind (!(eq3 (tv x (litP n c)) (b3 (litv n c x)))) ≤ 0 := by
  subst hl
  rw [tv_litP, eq3_refl]
  exact Nat.le_refl 0

/-- **Razborov-Smolensky over F_3 by counting**: every depth-d circuit with OR, AND, MOD_3 gates is approximated by
    an F_3 polynomial of degree <= (2t)^d, wrong on at most (OR/AND gates) * 2^n / 2^t inputs. -/
theorem circ_apx (n t : Nat) (ht : 1 ≤ t) : ∀ (d : Nat) (c : Cir d), Exists fun p => Good n t d c p
  | 0, c => by
    refine ⟨litP n c, litP_mem n c (fun m => m.length = n) (len_zeroV n) (len_unitV n c.1),
      litP_mem n c (fun m => ones m ≤ (t + t) ^ 0) (by show ones (zeroV n) ≤ 1; rw [ones_zeroV]; exact Nat.zero_le 1)
        (ones_unitV n c.1), ?_⟩
    have z : errC n (litP n c) (ev n 0 c) = 0 := by
      have : sumL (fun x => ind (wrong (litP n c) (ev n 0 c) x)) (allV n) ≤ sumL (fun _ => 0) (allV n) :=
        sumL_le_mem _ _ (allV n) (fun x hx => by
          exact lit_ok n c x (len_mem_all n x hx))
      rw [sumL_zero] at this
      exact Nat.le_zero.mp this
    show 2 ^ t * errC n (litP n c) (ev n 0 c) ≤ 0 * 2 ^ n
    rw [z, Nat.mul_zero]; exact Nat.zero_le _
  | d + 1, c => by
    obtain ⟨P, hk⟩ := kids_exist n t d (circ_apx n t ht d) c.2
    obtain ⟨Rs, hRs, hb⟩ := bad_bound n c.2.length t c.1 (fun x => mapE (fun k => ev n d k x) c.2) (fun x => len_mapE _ _)
    have hT := tuples_prop c.2.length t Rs hRs
    have hPl := kids_len n t d c.2 P hk
    have hPd := kids_deg n t d c.2 P hk
    refine ⟨gateP n c.1 P Rs, ?_, ?_, ?_⟩
    · cases hg : c.1 with
      | orG => exact qP_len n P hPl Rs
      | andG =>
        exact oneMinus_mem n _ (fun m => m.length = n) (len_zeroV n) (qP_len n _ (negsP_mem n (fun m => m.length = n) (len_zeroV n) P hPl) Rs)
      | modG =>
        have hc := catP_mem (fun m => m.length = n) P hPl
        exact pairsT_len n _ hc _ hc
    · have e : Rs.length * ((t + t) ^ d + (t + t) ^ d) = (t + t) ^ (d + 1) := by
        rw [hT.1]; show t * ((t + t) ^ d + (t + t) ^ d) = (t + t) ^ d * (t + t)
        generalize (t + t) ^ d = D; lib_nat
      cases hg : c.1 with
      | orG => intro s hs; rw [← e]; exact qP_deg n _ P hPd Rs s hs
      | andG =>
        intro s hs
        rw [← e]
        exact oneMinus_mem n _ (fun m => ones m ≤ Rs.length * ((t + t) ^ d + (t + t) ^ d))
          (by show ones (zeroV n) ≤ _; rw [ones_zeroV]; exact Nat.zero_le _)
          (qP_deg n _ _ (negsP_mem n (fun m => ones m ≤ (t + t) ^ d)
            (by show ones (zeroV n) ≤ _; rw [ones_zeroV]; exact Nat.zero_le _) P hPd) Rs) s hs
      | modG =>
        intro s hs
        have hc := catP_mem (fun m => ones m ≤ (t + t) ^ d) P hPd
        exact Nat.le_trans (pairsT_deg _ _ _ hc _ hc s hs) (deg_mul _ t ht)
    · have hpt : ∀ x, x ∈ allV n → ind (wrong (gateP n c.1 P Rs) (ev n (d + 1) c) x) ≤
          sumW n d x c.2 P + ind (badG c.1 Rs (mapE (fun k => ev n d k x) c.2)) := fun x hx =>
        wrong_le n t d c.1 c.2 P hk Rs hT.2 x (len_mem_all n x hx)
      have hsum := sumL_le_mem _ _ (allV n) hpt
      rw [sumL_add] at hsum
      show 2 ^ t * errC n (gateP n c.1 P Rs) (ev n (d + 1) c) ≤ (gcost c.1 + sumL (sz d) c.2) * 2 ^ n
      have e : (gcost c.1 + sumL (sz d) c.2) * 2 ^ n = sumL (sz d) c.2 * 2 ^ n + gcost c.1 * 2 ^ n := by
        generalize gcost c.1 = a; generalize sumL (sz d) c.2 = b; generalize 2 ^ n = w; lib_nat
      rw [e]
      exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) hsum) (mul_add_le _ _ _ _ _ (kids_err n t d c.2 P hk) hb)

end LibAccCircApx3

#print axioms LibAccCircApx3.eq3_refl
#print axioms LibAccCircApx3.kids_exist
#print axioms LibAccCircApx3.kids_len
#print axioms LibAccCircApx3.kids_deg
#print axioms LibAccCircApx3.ind_zero
#print axioms LibAccCircApx3.wrong_false
#print axioms LibAccCircApx3.add_zero_l
#print axioms LibAccCircApx3.kids_allVal
#print axioms LibAccCircApx3.mul_add_le
#print axioms LibAccCircApx3.kids_err
#print axioms LibAccCircApx3.sum_sel
#print axioms LibAccCircApx3.len_selZ
#print axioms LibAccCircApx3.mem_selZ
#print axioms LibAccCircApx3.sumL_false
#print axioms LibAccCircApx3.bad_bound
#print axioms LibAccCircApx3.ind_le_one
#print axioms LibAccCircApx3.len_mapE
#print axioms LibAccCircApx3.sumL_le_mem
#print axioms LibAccCircApx3.wrong_le
#print axioms LibAccCircApx3.deg_mul
#print axioms LibAccCircApx3.circ_apx
#print axioms LibAccCircApx3.lit_ok
