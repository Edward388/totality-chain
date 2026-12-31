/-
  bsd/GaussPrimUniq.lean — T39 goal BB-1q-4f (uniqueness of the primary factorization in Z[i]): if
  u·p_1···p_k = v·q_1···q_m with N(u) = N(v) = 1 and every p_i, q_j irreducible, primary and of norm > 1, then the
  lists are permutations of each other and u = v (prim_uniq). With bsd/GaussPrimFac.prim_factor this is the unique
  factorization of Gaussian integers of odd norm into primary irreducibles.
    one_r, one_l, add0, sq1, abs0, abs1, unit4   the four units of Z[i] (norm 1 gives 1, -1, i, -i)
    mul_cancel                                    cancellation by an element of positive norm
    dvd_unit, rearr, dvd_prod                     an irreducible dividing u·q_1···q_m divides some q_j
    assoc_eq                                      two primary irreducibles of norm > 1 dividing each other are equal
                                                  (bsd/GaussPrimary.prim_unique on the four associates)
    perm_refl, mem_split, perm_mem, gprod_perm    permutations of lists
    PI, prim_uniq                                 the statement
  Lean 4 core plus bsd/GaussPrimFac. Proofs by hand.
-/
import bsd.GaussPrimFac

namespace GaussPrimUniq
open LibInt EulerMatch GaussEuclid GaussNorm GaussPrime GaussBox GaussFactor GaussPrimFac

/-- A primary irreducible of norm > 1. -/
def PI (p : Int × Int) : Prop := GIrr p ∧ GaussPrimFac.Primary p ∧ ∃ n : Nat, 1 < n ∧ gnormI p = Int.ofNat n

theorem one_r (a b : Nat) (h : a * b = 1) : b = 1 := by
  cases b with
  | zero => exact Nat.noConfusion h
  | succ b =>
    cases b with
    | zero => rfl
    | succ b =>
      cases a with
      | zero =>
        have h' : 0 * (b + 1 + 1) = 1 := h
        rw [GaussIrrDiv.zero_mul'] at h'
        exact Nat.noConfusion h'
      | succ a =>
        cases a with
        | zero =>
          have h' : Nat.succ (Nat.succ (1 * b)) = Nat.succ 0 := h
          exact Nat.noConfusion (Nat.succ.inj h')
        | succ a =>
          have h' : Nat.succ (Nat.succ ((a + 1 + 1) * (b + 1) + a)) = Nat.succ 0 := h
          exact Nat.noConfusion (Nat.succ.inj h')

theorem one_l (a b : Nat) (h : a * b = 1) : a = 1 := by
  have hb := one_r a b h
  rw [hb] at h
  have h' : 0 + a = 1 := h
  rw [GaussIrrDiv.zero_add'] at h'
  exact h'

theorem add0 (m k : Nat) (h : m + k = 0) : m = 0 := by
  cases k with
  | zero => exact h
  | succ k => exact Nat.noConfusion h

theorem sq1 (A B : Nat) (h : A * A + B * B = 1) : (A = 1 ∧ B = 0) ∨ (A = 0 ∧ B = 1) := by
  cases B with
  | zero =>
    have h' : A * A = 1 := h
    exact Or.inl ⟨one_r A A h', rfl⟩
  | succ B =>
    cases A with
    | zero =>
      have h' : 0 * 0 + (B + 1) * (B + 1) = 1 := h
      rw [GaussIrrDiv.zero_mul', GaussIrrDiv.zero_add'] at h'
      exact Or.inr ⟨rfl, one_r _ _ h'⟩
    | succ A =>
      have h' : Nat.succ ((A + 1) * (A + 1) + ((B + 1) * B + B)) = Nat.succ 0 := h
      have h3 := add0 _ _ (Nat.succ.inj h')
      have h4 : Nat.succ ((A + 1) * A + A) = 0 := h3
      exact Nat.noConfusion h4

theorem abs0 : ∀ x : Int, absN x = 0 → x = 0
  | Int.ofNat j, h => by
    have h' : j = 0 := h
    rw [h']
    rfl
  | Int.negSucc j, h => by
    have h' : j + 1 = 0 := h
    exact Nat.noConfusion h'

theorem abs1 : ∀ x : Int, absN x = 1 → x = 1 ∨ x = -1
  | Int.ofNat j, h => by
    have h' : j = 1 := h
    rw [h']
    exact Or.inl rfl
  | Int.negSucc j, h => by
    have h' : j + 1 = 1 := h
    rw [Nat.succ.inj h']
    exact Or.inr rfl

/-- **The units of Z[i]: norm 1 means 1, -1, i or -i.** -/
theorem unit4 (e : Int × Int) (h : gnormI e = 1) : e = (1, 0) ∨ e = (-1, 0) ∨ e = (0, 1) ∨ e = (0, -1) := by
  obtain ⟨e1, e2⟩ := e
  have h1 : Int.ofNat (normN (e1, e2)) = Int.ofNat 1 := (norm_eq (e1, e2)).symm.trans h
  have h2 : absN e1 * absN e1 + absN e2 * absN e2 = 1 := Int.ofNat.inj h1
  cases sq1 _ _ h2 with
  | inl k =>
    obtain ⟨k1, k2⟩ := k
    rw [abs0 e2 k2]
    cases abs1 e1 k1 with
    | inl a =>
      rw [a]
      exact Or.inl rfl
    | inr a =>
      rw [a]
      exact Or.inr (Or.inl rfl)
  | inr k =>
    obtain ⟨k1, k2⟩ := k
    rw [abs0 e1 k1]
    cases abs1 e2 k2 with
    | inl a =>
      rw [a]
      exact Or.inr (Or.inr (Or.inl rfl))
    | inr a =>
      rw [a]
      exact Or.inr (Or.inr (Or.inr rfl))

/-- **Cancellation by an element of positive norm.** -/
theorem mul_cancel (q X Y : Int × Int) (n : Nat) (hn : 0 < n) (hqn : gnormI q = Int.ofNat n)
    (h : gmul q X = gmul q Y) : X = Y := by
  obtain ⟨q1, q2⟩ := q
  obtain ⟨x1, x2⟩ := X
  obtain ⟨y1, y2⟩ := Y
  have h1 : q1 * x1 - q2 * x2 = q1 * y1 - q2 * y2 := congrArg Prod.fst h
  have h2 : q1 * x2 + q2 * x1 = q1 * y2 + q2 * y1 := congrArg Prod.snd h
  have k1 : Int.ofNat n * x1 = Int.ofNat n * y1 := by
    rw [← hqn]
    show (q1 * q1 + q2 * q2) * x1 = (q1 * q1 + q2 * q2) * y1
    have a1 : (q1 * q1 + q2 * q2) * x1 = q1 * (q1 * x1 - q2 * x2) + q2 * (q1 * x2 + q2 * x1) := by lib_int
    have a2 : (q1 * q1 + q2 * q2) * y1 = q1 * (q1 * y1 - q2 * y2) + q2 * (q1 * y2 + q2 * y1) := by lib_int
    rw [a1, a2, h1, h2]
  have k2 : Int.ofNat n * x2 = Int.ofNat n * y2 := by
    rw [← hqn]
    show (q1 * q1 + q2 * q2) * x2 = (q1 * q1 + q2 * q2) * y2
    have a1 : (q1 * q1 + q2 * q2) * x2 = q1 * (q1 * x2 + q2 * x1) - q2 * (q1 * x1 - q2 * x2) := by lib_int
    have a2 : (q1 * q1 + q2 * q2) * y2 = q1 * (q1 * y2 + q2 * y1) - q2 * (q1 * y1 - q2 * y2) := by lib_int
    rw [a1, a2, h1, h2]
  rw [GaussDvdDec.cancel n hn x1 y1 k1, GaussDvdDec.cancel n hn x2 y2 k2]

/-- **An element of norm > 1 does not divide a unit.** -/
theorem dvd_unit (p v : Int × Int) (n : Nat) (hn : 1 < n) (hpn : gnormI p = Int.ofNat n) (hv : gnormI v = 1)
    (h : GDvd p v) : False := by
  obtain ⟨c, hc⟩ := h
  have e1 : gnormI v = gnormI p * gnormI c := by rw [hc, norm_mul]
  rw [hv, hpn, norm_eq c] at e1
  have e2 : 1 = n * normN c := Int.ofNat.inj e1
  have e3 := one_l n (normN c) e2.symm
  rw [e3] at hn
  exact Nat.lt_irrefl 1 hn

theorem rearr (v q P : Int × Int) : gmul v (gmul q P) = gmul q (gmul v P) := by
  rw [← id4, gm_comm v q, id4]

/-- **An irreducible dividing v·q_1···q_m divides v or some q_j.** -/
theorem dvd_prod (p : Int × Int) (hp : GIrr p) : ∀ (qs : List (Int × Int)) (v : Int × Int),
    GDvd p (gmul v (gprod qs)) → GDvd p v ∨ ∃ q, q ∈ qs ∧ GDvd p q
  | [], v, h => by
    have h' : GDvd p (gmul v (1, 0)) := h
    rw [GaussIrr.g_mul_one] at h'
    exact Or.inl h'
  | q :: qs, v, h => by
    have h' : GDvd p (gmul v (gmul q (gprod qs))) := h
    rw [rearr v q (gprod qs)] at h'
    cases gauss_euclid p q _ hp h' with
    | inl h1 => exact Or.inr ⟨q, List.Mem.head _, h1⟩
    | inr h2 =>
      cases dvd_prod p hp qs v h2 with
      | inl h3 => exact Or.inl h3
      | inr h3 =>
        obtain ⟨r, hr, hd⟩ := h3
        exact Or.inr ⟨r, List.Mem.tail _ hr, hd⟩

/-- **Two primary irreducibles of norm > 1 with p | q are equal.** -/
theorem assoc_eq (p q : Int × Int) (hp : PI p) (hq : PI q) (h : GDvd p q) : p = q := by
  obtain ⟨x, y⟩ := q
  obtain ⟨_, ⟨c', w', hpy, hps⟩, np, hnp, hpn⟩ := hp
  obtain ⟨hqI, ⟨c, w, hqy, hqs⟩, nq, hnq, hqn⟩ := hq
  cases hqI p h with
  | inl hu =>
    obtain ⟨v, hv⟩ := hu
    exact (dvd_unit p (1, 0) np hnp hpn rfl ⟨v, hv.symm⟩).elim
  | inr hqp =>
    obtain ⟨e, he⟩ := hqp
    obtain ⟨f, hf⟩ := h
    have k : gmul (x, y) (gmul e f) = gmul (x, y) (1, 0) := by
      rw [GaussIrr.g_mul_one, ← id4, ← he, ← hf]
    have k2 := mul_cancel (x, y) _ _ nq (Nat.lt_trans (Nat.lt_succ_self 0) hnq) hqn k
    have k3 := unit_norm e f k2
    rw [norm_eq e, norm_eq f] at k3
    have k4 : normN e * normN f = 1 := Int.ofNat.inj k3
    have hE : gnormI e = 1 := by
      rw [norm_eq e, one_l _ _ k4]
      rfl
    have pu := GaussPrimary.prim_unique x y c w hqy hqs
    cases unit4 e hE with
    | inl a =>
      rw [a, GaussIrr.g_mul_one] at he
      exact he
    | inr a =>
      cases a with
      | inl a =>
        rw [a] at he
        have pe2 : p = (-x, -y) := by
          rw [he]
          show (x * (-1) - y * 0, x * 0 + y * (-1)) = (-x, -y)
          exact pe _ _ _ _ (by lib_int) (by lib_int)
        subst pe2
        exact (pu.1 c' w' hpy hps).elim
      | inr a =>
        cases a with
        | inl a =>
          rw [a] at he
          have pe2 : p = (-y, x) := by
            rw [he]
            show (x * 0 - y * 1, x * 1 + y * 0) = (-y, x)
            exact pe _ _ _ _ (by lib_int) (by lib_int)
          subst pe2
          exact (pu.2.1 c' w' hpy hps).elim
        | inr a =>
          rw [a] at he
          have pe2 : p = (y, -x) := by
            rw [he]
            show (x * 0 - y * (-1), x * (-1) + y * 0) = (y, -x)
            exact pe _ _ _ _ (by lib_int) (by lib_int)
          subst pe2
          exact (pu.2.2 c' w' hpy hps).elim

theorem perm_refl : ∀ l : List (Int × Int), List.Perm l l
  | [] => List.Perm.nil
  | a :: l => List.Perm.cons a (perm_refl l)

theorem mem_split (q : Int × Int) : ∀ qs : List (Int × Int), q ∈ qs → ∃ qs', List.Perm (q :: qs') qs
  | [], h => by cases h
  | b :: t, h => by
    cases h with
    | head => exact ⟨t, perm_refl _⟩
    | tail _ h' =>
      obtain ⟨t', ht⟩ := mem_split q t h'
      exact ⟨b :: t', List.Perm.trans (List.Perm.swap b q t') (List.Perm.cons b ht)⟩

theorem perm_mem {l1 l2 : List (Int × Int)} (h : List.Perm l1 l2) : ∀ x, x ∈ l1 → x ∈ l2 := by
  induction h with
  | nil => exact fun _ hm => hm
  | cons a _ ih =>
    intro x hm
    cases hm with
    | head => exact List.Mem.head _
    | tail _ hm => exact List.Mem.tail _ (ih x hm)
  | swap a b l =>
    intro x hm
    cases hm with
    | head => exact List.Mem.tail _ (List.Mem.head _)
    | tail _ hm =>
      cases hm with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (List.Mem.tail _ hm)
  | trans _ _ ih1 ih2 => exact fun x hm => ih2 x (ih1 x hm)

theorem gprod_perm {l1 l2 : List (Int × Int)} (h : List.Perm l1 l2) : gprod l1 = gprod l2 := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    show gmul a _ = gmul a _
    rw [ih]
  | swap a b l =>
    show gmul b (gmul a (gprod l)) = gmul a (gmul b (gprod l))
    exact rearr b a (gprod l)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Uniqueness of the primary factorization in Z[i].** -/
theorem prim_uniq : ∀ (ps qs : List (Int × Int)) (u v : Int × Int), (∀ p, p ∈ ps → PI p) → (∀ q, q ∈ qs → PI q) →
    gnormI u = 1 → gnormI v = 1 → gmul u (gprod ps) = gmul v (gprod qs) → List.Perm ps qs ∧ u = v
  | [], qs, u, v, _, hqs, hu, _, h => by
    cases qs with
    | nil =>
      refine ⟨List.Perm.nil, ?_⟩
      have h' : gmul u (1, 0) = gmul v (1, 0) := h
      rw [GaussIrr.g_mul_one, GaussIrr.g_mul_one] at h'
      exact h'
    | cons q qs' =>
      obtain ⟨_, _, n, hn, hqn⟩ := hqs q (List.Mem.head _)
      have h' : gmul u (1, 0) = gmul v (gmul q (gprod qs')) := h
      rw [GaussIrr.g_mul_one, rearr v q (gprod qs')] at h'
      exact (dvd_unit q u n hn hqn hu ⟨gmul v (gprod qs'), h'⟩).elim
  | p :: ps, qs, u, v, hps, hqs, hu, hv, h => by
    obtain ⟨hpI, _, n, hn, hpn⟩ := hps p (List.Mem.head _)
    have hd : GDvd p (gmul v (gprod qs)) := ⟨gmul u (gprod ps), by rw [← h]; exact rearr u p (gprod ps)⟩
    cases dvd_prod p hpI qs v hd with
    | inl hpv => exact (dvd_unit p v n hn hpn hv hpv).elim
    | inr hq =>
      obtain ⟨q, hqm, hpq⟩ := hq
      have e : p = q := assoc_eq p q (hps p (List.Mem.head _)) (hqs q hqm) hpq
      subst e
      obtain ⟨qs', hsp⟩ := mem_split p qs hqm
      have hg : gprod qs = gmul p (gprod qs') := (gprod_perm hsp).symm
      have h1 : gmul u (gmul p (gprod ps)) = gmul v (gmul p (gprod qs')) := by
        rw [hg] at h
        exact h
      rw [rearr u p, rearr v p] at h1
      have h3 := mul_cancel p _ _ n (Nat.lt_trans (Nat.lt_succ_self 0) hn) hpn h1
      obtain ⟨hperm, huv⟩ := prim_uniq ps qs' u v (fun r hr => hps r (List.Mem.tail _ hr))
        (fun r hr => hqs r (perm_mem hsp r (List.Mem.tail _ hr))) hu hv h3
      exact ⟨List.Perm.trans (List.Perm.cons p hperm) hsp, huv⟩

end GaussPrimUniq

#print axioms GaussPrimUniq.PI
#print axioms GaussPrimUniq.one_r
#print axioms GaussPrimUniq.one_l
#print axioms GaussPrimUniq.add0
#print axioms GaussPrimUniq.sq1
#print axioms GaussPrimUniq.abs0
#print axioms GaussPrimUniq.abs1
#print axioms GaussPrimUniq.unit4
#print axioms GaussPrimUniq.mul_cancel
#print axioms GaussPrimUniq.dvd_unit
#print axioms GaussPrimUniq.rearr
#print axioms GaussPrimUniq.dvd_prod
#print axioms GaussPrimUniq.assoc_eq
#print axioms GaussPrimUniq.perm_refl
#print axioms GaussPrimUniq.mem_split
#print axioms GaussPrimUniq.perm_mem
#print axioms GaussPrimUniq.gprod_perm
#print axioms GaussPrimUniq.prim_uniq
