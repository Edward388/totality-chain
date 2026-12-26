/-
  lib/acc/AccQExt.lean — T46 shared library, P vs NP cell 5' (round 603, Yu ladder Y6a). Quadratic extensions of a
  constructive field of characteristic 3, for the field that Yu's Lemma 6 needs. For a non-square beta of a field F on
  R, qR K beta is the ring R x R with (a, b)(c, d) = (ac + beta bd, ad + bc), and qF is its field structure (zero test
  componentwise, inverse (a, -b) / (a^2 - beta b^2)). If both beta and -beta are non-squares, then s = (0, 1) and -s are
  non-squares of the extension (ns_s, ns_negs), so the construction can be repeated. emb c = (c, 0) is a ring map
  (emb_add, emb_mul, emb_neg) that keeps the zero test (dz_emb). dbl doubles a list of distinct scalars (dbl_dist,
  dbl_len).
    pair_eq, qR, qnorm, qnorm_ne, qF, qF_one, neg_one_ne, sq_s_absurd, ns_s, ns_negs, emb, emb_add, emb_mul, emb_neg,
    emb_zero, emb_one, dz_emb, mem_app_or, dist_app, mem_map_inv, dist_map, dbl, dbl_dist, len_app, len_map, dbl_len
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccThm7
namespace LibAccQExt
set_option autoImplicit false
open DetChain
open LibAccThm5Lin (Fld)
open LibAccAvoid (Dist)

variable {R : Type}

theorem pair_eq {X : Type} {a b c d : X} (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := by rw [h1, h2]

/-- The quadratic extension ring R[s]/(s^2 - beta). -/
def qR (K : CRing R) (β : R) : CRing (R × R) where
  add := fun p q => (K.add p.1 q.1, K.add p.2 q.2)
  mul := fun p q => (K.add (K.mul p.1 q.1) (K.mul β (K.mul p.2 q.2)), K.add (K.mul p.1 q.2) (K.mul p.2 q.1))
  neg := fun p => (K.neg p.1, K.neg p.2)
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add_assoc := fun p q r => by try dsimp only
                               exact pair_eq (by lib_ring) (by lib_ring)
  add_comm := fun p q => by try dsimp only
                            exact pair_eq (by lib_ring) (by lib_ring)
  zero_add := fun p => by try dsimp only
                          exact pair_eq (by lib_ring) (by lib_ring)
  add_neg := fun p => by try dsimp only
                         exact pair_eq (by lib_ring) (by lib_ring)
  mul_assoc := fun p q r => by try dsimp only
                               exact pair_eq (by lib_ring) (by lib_ring)
  mul_comm := fun p q => by try dsimp only
                            exact pair_eq (by lib_ring) (by lib_ring)
  one_mul := fun p => by try dsimp only
                         exact pair_eq (by lib_ring) (by lib_ring)
  distrib := fun p q r => by try dsimp only
                             exact pair_eq (by lib_ring) (by lib_ring)

variable {K : CRing R}

/-- The norm a^2 - beta b^2. -/
def qnorm (K : CRing R) (β : R) (p : R × R) : R := K.add (K.mul p.1 p.1) (K.neg (K.mul β (K.mul p.2 p.2)))

theorem qnorm_ne (F : Fld K) (β : R) (hβ : ∀ c, K.mul c c ≠ β) (p : R × R) (hp : (F.dz p.1 && F.dz p.2) = false) :
    F.dz (qnorm K β p) = false := by
  cases hn : F.dz (qnorm K β p) with
  | false => rfl
  | true =>
    exfalso
    have h0 : qnorm K β p = K.zero := F.hz _ hn
    cases e2 : F.dz p.2 with
    | false =>
      apply hβ (K.mul p.1 (F.inv p.2))
      have hi := F.hinv p.2 e2
      rw [show K.mul (K.mul p.1 (F.inv p.2)) (K.mul p.1 (F.inv p.2))
          = K.add (K.mul (qnorm K β p) (K.mul (F.inv p.2) (F.inv p.2))) (K.mul β (K.mul (K.mul (F.inv p.2) p.2) (K.mul (F.inv p.2) p.2))) by
            unfold qnorm; lib_ring, h0, hi]
      lib_ring
    | true =>
      have z2 : p.2 = K.zero := F.hz _ e2
      cases e1 : F.dz p.1 with
      | true => rw [e1, e2] at hp; exact Bool.noConfusion hp
      | false =>
        apply F.hnz p.1 e1
        have hi := F.hinv p.1 e1
        have q : K.mul p.1 p.1 = K.zero := by
          have e : K.mul p.1 p.1 = K.add (qnorm K β p) (K.mul β (K.mul p.2 p.2)) := by unfold qnorm; lib_ring
          rw [e, h0, z2]; lib_ring
        rw [show p.1 = K.mul (K.mul (F.inv p.1) p.1) p.1 by rw [hi]; lib_ring,
          show K.mul (K.mul (F.inv p.1) p.1) p.1 = K.mul (F.inv p.1) (K.mul p.1 p.1) by lib_ring, q]
        lib_ring

/-- The field structure of the extension. -/
def qF (F : Fld K) (β : R) (hβ : ∀ c, K.mul c c ≠ β) : Fld (qR K β) where
  dz := fun p => F.dz p.1 && F.dz p.2
  hz := fun p h => by
    cases e1 : F.dz p.1 with
    | false => rw [e1] at h; exact Bool.noConfusion h
    | true =>
      cases e2 : F.dz p.2 with
      | false => rw [e1, e2] at h; exact Bool.noConfusion h
      | true => exact Eq.trans (show p = (p.1, p.2) from rfl) (pair_eq (F.hz _ e1) (F.hz _ e2))
  hnz := fun p h e => by
    have t1 : F.dz p.1 = true := by rw [e]; exact F.dz_zero
    have t2 : F.dz p.2 = true := by rw [e]; exact F.dz_zero
    rw [t1, t2] at h; exact Bool.noConfusion h
  inv := fun p => (K.mul p.1 (F.inv (qnorm K β p)), K.neg (K.mul p.2 (F.inv (qnorm K β p))))
  hinv := fun p h => by
    have hn := F.hinv _ (qnorm_ne F β hβ p h)
    show (K.add (K.mul (K.mul p.1 (F.inv (qnorm K β p))) p.1) (K.mul β (K.mul (K.neg (K.mul p.2 (F.inv (qnorm K β p)))) p.2)),
      K.add (K.mul (K.mul p.1 (F.inv (qnorm K β p))) p.2) (K.mul (K.neg (K.mul p.2 (F.inv (qnorm K β p)))) p.1)) = (K.one, K.zero)
    refine pair_eq ?_ (by lib_ring)
    rw [← hn]; unfold qnorm; lib_ring
  three := by
    show (K.add K.one (K.add K.one K.one), K.add K.zero (K.add K.zero K.zero)) = (K.zero, K.zero)
    exact pair_eq F.three (by lib_ring)

theorem qF_one (F : Fld K) (h1 : F.dz K.one = false) (β : R) (hβ : ∀ c, K.mul c c ≠ β) :
    (qF F β hβ).dz (qR K β).one = false := by
  show (F.dz K.one && F.dz K.zero) = false
  rw [h1]; rfl

theorem neg_one_ne (F : Fld K) (h1 : F.dz K.one = false) : F.dz (K.neg K.one) = false := by
  cases e : F.dz (K.neg K.one) with
  | false => rfl
  | true =>
    have z := F.hz _ e
    have q : K.one = K.zero := by
      rw [show K.one = K.neg (K.neg K.one) by lib_ring, z]; lib_ring
    rw [q, F.dz_zero] at h1; exact Bool.noConfusion h1

/-- A square (c, d)^2 with first part 0 and second part nonzero gives a square root of -beta. -/
theorem sq_s_absurd (F : Fld K) (β : R) (hβ' : ∀ c, K.mul c c ≠ K.neg β) (z : R × R)
    (h0 : ((qR K β).mul z z).1 = K.zero) (h2 : F.dz ((qR K β).mul z z).2 = false) : False := by
  cases ed : F.dz z.2 with
  | true =>
    have d0 : z.2 = K.zero := F.hz _ ed
    apply F.hnz _ h2
    show K.add (K.mul z.1 z.2) (K.mul z.2 z.1) = K.zero
    rw [d0]; lib_ring
  | false =>
    have hi := F.hinv z.2 ed
    have h0' : K.add (K.mul z.1 z.1) (K.mul β (K.mul z.2 z.2)) = K.zero := h0
    apply hβ' (K.mul z.1 (F.inv z.2))
    rw [show K.mul (K.mul z.1 (F.inv z.2)) (K.mul z.1 (F.inv z.2))
        = K.add (K.mul (K.add (K.mul z.1 z.1) (K.mul β (K.mul z.2 z.2))) (K.mul (F.inv z.2) (F.inv z.2)))
            (K.neg (K.mul β (K.mul (K.mul (F.inv z.2) z.2) (K.mul (F.inv z.2) z.2)))) by lib_ring, h0', hi]
    lib_ring

/-- **s = (0, 1) is a non-square of the extension.** -/
theorem ns_s (F : Fld K) (h1 : F.dz K.one = false) (β : R) (hβ' : ∀ c, K.mul c c ≠ K.neg β) :
    ∀ z, (qR K β).mul z z ≠ (K.zero, K.one) := fun z h =>
  sq_s_absurd F β hβ' z (congrArg Prod.fst h) (by rw [congrArg Prod.snd h]; exact h1)

/-- **-s is a non-square of the extension.** -/
theorem ns_negs (F : Fld K) (h1 : F.dz K.one = false) (β : R) (hβ' : ∀ c, K.mul c c ≠ K.neg β) :
    ∀ z, (qR K β).mul z z ≠ (qR K β).neg (K.zero, K.one) := fun z h =>
  sq_s_absurd F β hβ' z ((congrArg Prod.fst h).trans (by show K.neg K.zero = K.zero; lib_ring))
    (by rw [congrArg Prod.snd h]; exact neg_one_ne F h1)

/-- The embedding c -> (c, 0). -/
def emb (K : CRing R) (c : R) : R × R := (c, K.zero)

theorem emb_add (β a b : R) : emb K (K.add a b) = (qR K β).add (emb K a) (emb K b) :=
  pair_eq rfl (by show K.zero = K.add K.zero K.zero; lib_ring)

theorem emb_mul (β a b : R) : emb K (K.mul a b) = (qR K β).mul (emb K a) (emb K b) :=
  pair_eq (by show K.mul a b = K.add (K.mul a b) (K.mul β (K.mul K.zero K.zero)); lib_ring)
    (by show K.zero = K.add (K.mul a K.zero) (K.mul K.zero b); lib_ring)

theorem emb_neg (β a : R) : emb K (K.neg a) = (qR K β).neg (emb K a) :=
  pair_eq rfl (by show K.zero = K.neg K.zero; lib_ring)

theorem emb_zero (β : R) : emb K K.zero = (qR K β).zero := rfl

theorem emb_one (β : R) : emb K K.one = (qR K β).one := rfl

theorem dz_emb (F : Fld K) (β : R) (hβ : ∀ c, K.mul c c ≠ β) (c : R) : (qF F β hβ).dz (emb K c) = F.dz c := by
  show (F.dz c && F.dz K.zero) = F.dz c
  rw [F.dz_zero]; cases F.dz c <;> rfl

theorem mem_app_or {X : Type} : ∀ (L1 L2 : List X) x, x ∈ L1 ++ L2 → x ∈ L1 ∨ x ∈ L2
  | [], _, _, h => Or.inr h
  | a :: L1, L2, x, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h2 =>
      cases mem_app_or L1 L2 x h2 with
      | inl h3 => exact Or.inl (List.Mem.tail a h3)
      | inr h3 => exact Or.inr h3

theorem dist_app (F : Fld K) : ∀ (L1 L2 : List R), Dist F L1 → Dist F L2 →
    (∀ x, x ∈ L1 → ∀ y, y ∈ L2 → F.dz (K.add x (K.neg y)) = false) → Dist F (L1 ++ L2)
  | [], _, _, h2, _ => h2
  | x :: L1, L2, h1, h2, hc => ⟨fun d hd => by
      cases mem_app_or L1 L2 d hd with
      | inl h => exact h1.1 d h
      | inr h => exact hc x (List.Mem.head L1) d h,
    dist_app F L1 L2 h1.2 h2 (fun a ha b hb => hc a (List.Mem.tail x ha) b hb)⟩

theorem mem_map_inv {X Y : Type} (f : X → Y) : ∀ (L : List X) y, y ∈ L.map f → ∃ x, x ∈ L ∧ y = f x
  | [], _, h => nomatch h
  | x :: L, y, h => by
    cases h with
    | head => exact ⟨x, List.Mem.head L, rfl⟩
    | tail _ h2 => obtain ⟨x', hx', e⟩ := mem_map_inv f L y h2; exact ⟨x', List.Mem.tail x hx', e⟩

/-- Pairs (c, t) for c in a distinct list stay distinct. -/
theorem dist_map (F : Fld K) (β : R) (hβ : ∀ c, K.mul c c ≠ β) (t : R) : ∀ L : List R, Dist F L →
    Dist (qF F β hβ) (L.map (fun c => (c, t)))
  | [], _ => trivial
  | c :: L, h => ⟨fun d hd => by
      obtain ⟨x, hx, e⟩ := mem_map_inv _ L d hd
      rw [e]
      show (F.dz (K.add c (K.neg x)) && F.dz (K.add t (K.neg t))) = false
      rw [h.1 x hx]; rfl,
    dist_map F β hβ t L h.2⟩

def dbl (K : CRing R) (L : List R) : List (R × R) := L.map (fun c => (c, K.zero)) ++ L.map (fun c => (c, K.one))

theorem dbl_dist (F : Fld K) (h1 : F.dz K.one = false) (β : R) (hβ : ∀ c, K.mul c c ≠ β) (L : List R) (hL : Dist F L) :
    Dist (qF F β hβ) (dbl K L) :=
  dist_app (qF F β hβ) _ _ (dist_map F β hβ K.zero L hL) (dist_map F β hβ K.one L hL) (fun x hx y hy => by
    obtain ⟨a, _, ea⟩ := mem_map_inv _ L x hx
    obtain ⟨b, _, eb⟩ := mem_map_inv _ L y hy
    rw [ea, eb]
    show (F.dz (K.add a (K.neg b)) && F.dz (K.add K.zero (K.neg K.one))) = false
    rw [show K.add K.zero (K.neg K.one) = K.neg K.one by lib_ring, neg_one_ne F h1]
    cases F.dz (K.add a (K.neg b)) <;> rfl)

theorem len_app {X : Type} : ∀ (L1 L2 : List X), (L1 ++ L2).length = L1.length + L2.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: L1, L2' => (congrArg (· + 1) (len_app L1 L2')).trans (Nat.add_right_comm _ _ _)

theorem len_map {X Y : Type} (f : X → Y) : ∀ L : List X, (L.map f).length = L.length
  | [] => rfl
  | _ :: L => congrArg (· + 1) (len_map f L)

theorem dbl_len (L : List R) : (dbl K L).length = L.length + L.length := by
  unfold dbl; rw [len_app, len_map, len_map]

end LibAccQExt

#print axioms LibAccQExt.pair_eq
#print axioms LibAccQExt.qR
#print axioms LibAccQExt.qnorm
#print axioms LibAccQExt.qnorm_ne
#print axioms LibAccQExt.qF
#print axioms LibAccQExt.qF_one
#print axioms LibAccQExt.neg_one_ne
#print axioms LibAccQExt.sq_s_absurd
#print axioms LibAccQExt.ns_s
#print axioms LibAccQExt.ns_negs
#print axioms LibAccQExt.emb
#print axioms LibAccQExt.emb_add
#print axioms LibAccQExt.emb_mul
#print axioms LibAccQExt.emb_neg
#print axioms LibAccQExt.emb_zero
#print axioms LibAccQExt.emb_one
#print axioms LibAccQExt.dz_emb
#print axioms LibAccQExt.mem_app_or
#print axioms LibAccQExt.dist_app
#print axioms LibAccQExt.mem_map_inv
#print axioms LibAccQExt.dist_map
#print axioms LibAccQExt.dbl
#print axioms LibAccQExt.dbl_dist
#print axioms LibAccQExt.len_app
#print axioms LibAccQExt.len_map
#print axioms LibAccQExt.dbl_len
