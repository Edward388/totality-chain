/-
  lib/acc/AccNWDesignQ.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: the design bound in the
  form used by the reconstruction (AccNWPiece). The points of the explicit generator run over AccNWGen.rng q
  (q - q, …, q - 1); these are pairwise distinct and below q, so their images in Z/p (p = q = k m + 1 prime) are
  pairwise distinct and the F_p design bound holds over them. The agreement list agrQ of AccNWSeed is agrN of AccNWFq
  with the arguments swapped. Two coefficient lists with entries below p whose lifted difference is the zero list
  are equal, so distinct coefficient lists of equal length meet in fewer than kk points.
    add_sub_self', mem_rngA, dist_rngA, mem_rng, dist_rng      the points
    mem_map', dist_map_mk                                      their images in Z/p
    nw_design_q                                                |agrN p p' (rng q)| < kk
    agrQ_eq                                                    agrQ (k m) pi pj l = agrN m pj pi l
    eq_of_sub_zero, mk_inj, allz_eq                            lifted difference zero ⇒ equal lists
    design_ne                                                  p ≠ p' (entries < q, lengths kk) ⇒ |agrQ| < kk
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWPiece

namespace LibAccNWDesignQ
open DetChain LibRing LibPoly LibMod LibZp LibEulerCrit LibLegSum LibFFInst LibAccNWDesign LibAccNWGen LibAccNWFq
open LibAccNWSeed

theorem add_sub_self' (a : Nat) : ∀ n : Nat, a + n - n = a
  | 0 => rfl
  | n + 1 => (LibAccNWView.succ_sub_succ' (a + n) n).trans (add_sub_self' a n)

theorem mem_rngA : ∀ (n r x : Nat), x ∈ rngA (r + n) n → r ≤ x ∧ x < r + n
  | 0, _, _, h => nomatch h
  | n + 1, r, x, h => by
    have e : r + (n + 1) = (r + 1) + n := by lib_nat
    have hd : r + (n + 1) - (n + 1) = r := add_sub_self' r (n + 1)
    have h' : x ∈ (r + (n + 1) - (n + 1)) :: rngA (r + (n + 1)) n := h
    rw [hd, e] at h'
    cases h' with
    | head => exact ⟨Nat.le_refl r, Nat.lt_add_of_pos_right (Nat.succ_pos n)⟩
    | tail _ h2 =>
      have ih := mem_rngA n (r + 1) x h2
      exact ⟨Nat.le_of_succ_le ih.1, Nat.lt_of_lt_of_le ih.2 (Nat.le_of_eq e.symm)⟩

theorem dist_rngA : ∀ (n r : Nat), Dist (rngA (r + n) n)
  | 0, _ => trivial
  | n + 1, r => by
    have e : r + (n + 1) = (r + 1) + n := by lib_nat
    have hd : r + (n + 1) - (n + 1) = r := add_sub_self' r (n + 1)
    show Dist ((r + (n + 1) - (n + 1)) :: rngA (r + (n + 1)) n)
    rw [hd, e]
    exact ⟨fun b hb hbr => absurd (hbr ▸ (mem_rngA n (r + 1) b hb).1) (Nat.not_succ_le_self r), dist_rngA n (r + 1)⟩

theorem mem_rng (q x : Nat) (h : x ∈ rng q) : x < q := by
  have h' : x ∈ rngA (0 + q) q := (Nat.zero_add q).symm ▸ h
  exact (Nat.zero_add q) ▸ (mem_rngA q 0 x h').2

theorem dist_rng (q : Nat) : Dist (rng q) := by
  have h := dist_rngA q 0
  rw [Nat.zero_add] at h
  exact h

theorem mem_map' {A B : Type} (g : A → B) (b : B) : ∀ L : List A, b ∈ L.map g → ∃ a, a ∈ L ∧ g a = b
  | [], h => nomatch h
  | a :: L, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h2 =>
      match mem_map' g b L h2 with
      | ⟨a', ha, he⟩ => exact ⟨a', List.Mem.tail _ ha, he⟩

variable (m : Nat)

theorem mk_inj (a b : Nat) (ha : a < k m + 1) (hb : b < k m + 1) (h : mk (k m) a = mk (k m) b) : a = b := by
  have h1 := val_inj m h
  have e1 : (mk (k m) a).val = a := md_of_lt (pos (k m)) ha
  have e2 : (mk (k m) b).val = b := md_of_lt (pos (k m)) hb
  rw [e1, e2] at h1
  exact h1

theorem dist_map_mk : ∀ L : List Nat, Dist L → (∀ x, x ∈ L → x < k m + 1) → Dist (L.map (mk (k m)))
  | [], _, _ => trivial
  | a :: L, hd, hb => by
    show Dist (mk (k m) a :: L.map (mk (k m)))
    refine ⟨fun b hm he => ?_, dist_map_mk L hd.2 (fun x hx => hb x (List.Mem.tail _ hx))⟩
    match mem_map' (mk (k m)) b L hm with
    | ⟨a', ha', hg⟩ =>
      have e : a' = a := mk_inj m a' a (hb a' (List.Mem.tail _ ha')) (hb a (List.Mem.head _)) (hg.trans he)
      exact hd.1 a' ha' e

/-- **The design bound over the generator's points.** -/
theorem nw_design_q (hp : Prime1 (k m)) (kk : Nat) (p p' : List Nat) (hl : p.length = kk) (hl' : p'.length = kk)
    (hpq : ¬ AllZ (znR (k m)) (diffP (znR (k m)) (liftP m p) (liftP m p'))) :
    (agrN m p p' (rng (k m + 1))).length < kk := by
  have hlen : ∀ q : List Nat, (liftP m q).length = q.length := by
    intro q; induction q with
    | nil => rfl
    | cons _ q ih => exact congrArg (· + 1) ih
  have h := nw_design (znR (k m)) (zp_noZD (k m) hp) kk (liftP m p) (liftP m p') ((rng (k m + 1)).map (mk (k m)))
    (dist_map_mk m _ (dist_rng _) (mem_rng _)) ((hlen p).trans hl) ((hlen p').trans hl') hpq
  rw [← len_agr_map]
  exact h

theorem agrQ_eq (pi pj : List Nat) : ∀ l : List Nat, agrQ (k m) pi pj l = agrN m pj pi l
  | [] => rfl
  | x :: l => by
    unfold agrQ agrN
    cases Nat.decEq (evq (k m + 1) pj x) (evq (k m + 1) pi x) with
    | isTrue _ => exact congrArg (x :: ·) (agrQ_eq pi pj l)
    | isFalse _ => exact agrQ_eq pi pj l

theorem eq_of_sub_zero {R : Type} (K : CRing R) (a b : R) (h : K.add a (K.neg b) = K.zero) : a = b := by
  have h1 : K.add (K.add a (K.neg b)) b = b := by rw [h]; exact K.zero_add b
  rw [K.add_assoc, K.add_comm (K.neg b) b, K.add_neg, K.add_comm, K.zero_add] at h1
  exact h1

theorem allz_eq : ∀ (p p' : List Nat), p.length = p'.length → (∀ c, c ∈ p → c < k m + 1) → (∀ c, c ∈ p' → c < k m + 1) →
    AllZ (znR (k m)) (diffP (znR (k m)) (liftP m p) (liftP m p')) → p = p'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => Nat.noConfusion h
  | _ :: _, [], h, _, _, _ => Nat.noConfusion h
  | a :: p, b :: p', h, ha, hb, hz => by
    have hz' : (znR (k m)).add (mk (k m) a) ((znR (k m)).neg (mk (k m) b)) = (znR (k m)).zero ∧
        AllZ (znR (k m)) (diffP (znR (k m)) (liftP m p) (liftP m p')) := hz
    have e1 : a = b := mk_inj m a b (ha a (List.Mem.head _)) (hb b (List.Mem.head _))
      (eq_of_sub_zero (znR (k m)) _ _ hz'.1)
    rw [e1, allz_eq p p' (Nat.succ.inj h) (fun c hc => ha c (List.Mem.tail _ hc)) (fun c hc => hb c (List.Mem.tail _ hc)) hz'.2]

/-- **Distinct coefficient lists meet in fewer than kk points.** -/
theorem design_ne (hp : Prime1 (k m)) (kk : Nat) (pi pj : List Nat) (hl : pi.length = kk) (hl' : pj.length = kk)
    (hc : ∀ c, c ∈ pi → c < k m + 1) (hc' : ∀ c, c ∈ pj → c < k m + 1) (hne : pj ≠ pi) :
    (agrQ (k m) pi pj (rng (k m + 1))).length < kk := by
  rw [agrQ_eq]
  exact nw_design_q m hp kk pj pi hl' hl (fun hz => hne (allz_eq m pj pi (hl'.trans hl.symm) hc' hc hz))

end LibAccNWDesignQ

#print axioms LibAccNWDesignQ.add_sub_self'
#print axioms LibAccNWDesignQ.mem_rngA
#print axioms LibAccNWDesignQ.dist_rngA
#print axioms LibAccNWDesignQ.mem_rng
#print axioms LibAccNWDesignQ.dist_rng
#print axioms LibAccNWDesignQ.mem_map'
#print axioms LibAccNWDesignQ.mk_inj
#print axioms LibAccNWDesignQ.dist_map_mk
#print axioms LibAccNWDesignQ.nw_design_q
#print axioms LibAccNWDesignQ.agrQ_eq
#print axioms LibAccNWDesignQ.eq_of_sub_zero
#print axioms LibAccNWDesignQ.allz_eq
#print axioms LibAccNWDesignQ.design_ne
