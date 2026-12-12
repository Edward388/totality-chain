/-
  lang/SphereCap — SC_MAP step S4d (Poincaré duality for the Betti Weil cohomology), top degree of a sphere: the cap
  product with the fundamental cycle ∂Δ is an isomorphism H^d(∂Δ) → H_0(∂Δ). For Δ = x :: t (x not among t,
  |t| = d + 1, d ≥ 1), every d-cochain φ and every 0-cocycle ψ on ∂Δ (δψ = 0 on the edges),
      ⟨ψ, ∂Δ ∩_d φ⟩ = ψ(x) · ⟨φ, ∂Δ⟩.                                                            (sphere_cap)
  ψ is constant on the vertices of Δ (lang/SphereLow, i = 0), and on a face σ of ∂Δ the cup product is
  (φ ∪_d ψ)(σ) = φ(σ) ψ(last vertex of σ) (lib/SimpCap.ev_cap). So the class of ∂Δ ∩ φ in H_0 = R (paired with
  the constant 0-cocycles) is ⟨φ, ∂Δ⟩, and H^d(∂Δ) ≅ R by evaluation on ∂Δ (lang/SphereTop, lib/SphereFund):
  [∂Δ] ∩ − : H^d → H_0 is an isomorphism, Poincaré duality in degree d of the sphere.
    nil_false', mem_map_ex', one_elt', sub_cons, sub_refl, append_nil', sub_del, sub_tail, sub_drop, len_del, len_drop, take_all, mem_app1, mem_rng_lt, supp_bd,
    const0, sphere_cap
  Lean 4 core plus lang/SphereHom; proofs by hand (lib_ring), no axioms.
-/
import lang.SphereHom

namespace SphereCap

open DetChain LibSum SimpCup SimpCob SphereTop SphereLow LibSimpCap LibSphereFund

theorem nil_false' {α : Type} (a : α) (h : List.Mem a []) : False := by
  cases h

theorem mem_map_ex' {α β : Type} (f : α → β) (b : β) : ∀ l : List α, b ∈ l.map f → Exists fun a => a ∈ l ∧ b = f a
  | [], h => (nil_false' b h).elim
  | a :: l, h => by
    have h' : List.Mem b (f a :: l.map f) := h
    cases h' with
    | head => exact Exists.intro a (And.intro (List.Mem.head _) rfl)
    | tail _ h2 =>
      obtain ⟨c, hc, e⟩ := mem_map_ex' f b l h2
      exact Exists.intro c (And.intro (List.Mem.tail _ hc) e)

theorem one_elt' {α : Type} : ∀ l : List α, l.length = 1 → Exists fun a => l = [a]
  | [], h => Nat.noConfusion h
  | [a], _ => Exists.intro a rfl
  | _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)

theorem sub_cons (a : Nat) : ∀ (s l : List Nat), Sub s l → Sub s (a :: l)
  | [], l, _ => sub_nil (a :: l)
  | _ :: _, _, h => Or.inr h

theorem sub_refl : ∀ l : List Nat, Sub l l
  | [] => trivial
  | _ :: l => Or.inl (And.intro rfl (sub_refl l))

theorem sub_del : ∀ (l : List Nat) (i : Nat), Sub (del l i) l
  | [], _ => trivial
  | a :: l, 0 => sub_cons a l l (sub_refl l)
  | _ :: l, i + 1 => Or.inl (And.intro rfl (sub_del l i))

theorem sub_tail (b : Nat) (s : List Nat) : ∀ l : List Nat, Sub (b :: s) l → Sub s l
  | [], h => False.elim h
  | c :: l, h => by
    have h' : (b = c ∧ Sub s l) ∨ Sub (b :: s) l := h
    cases h' with
    | inl h1 => exact sub_cons c s l h1.2
    | inr h2 => exact sub_cons c s l (sub_tail b s l h2)

theorem sub_drop (l : List Nat) : ∀ (k : Nat) (s : List Nat), Sub s l → Sub (s.drop k) l
  | 0, _, h => h
  | _ + 1, [], _ => sub_nil l
  | k + 1, b :: s, h => sub_drop l k s (sub_tail b s l h)

theorem len_del : ∀ (l : List Nat) (i : Nat), i < l.length → (del l i).length + 1 = l.length
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => congrArg Nat.succ (len_del l i (Nat.lt_of_succ_lt_succ h))

theorem len_drop : ∀ (d : Nat) (σ : List Nat), σ.length = d + 1 → (σ.drop d).length = 1
  | 0, _, h => h
  | _ + 1, [], h => Nat.noConfusion h
  | d + 1, _ :: σ, h => len_drop d σ (Nat.succ.inj h)

theorem take_all (σ : List Nat) (d : Nat) (h : σ.length = d + 1) : σ.take (d + 1) = σ := by
  rw [← h]
  exact take_len σ

theorem mem_app1 (j n : Nat) : ∀ l : List Nat, j ∈ l ++ [n] → j ∈ l ∨ j = n
  | [], h => by
    have h' : List.Mem j [n] := h
    cases h' with
    | head => exact Or.inr rfl
    | tail _ h2 => exact (nil_false' j h2).elim
  | a :: l, h => by
    have h' : List.Mem j (a :: (l ++ [n])) := h
    cases h' with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h2 =>
      cases mem_app1 j n l h2 with
      | inl h3 => exact Or.inl (List.Mem.tail _ h3)
      | inr h3 => exact Or.inr h3

theorem mem_rng_lt : ∀ (n j : Nat), j ∈ rng n → j < n
  | 0, j, h => (nil_false' j h).elim
  | n + 1, j, h =>
    match mem_app1 j n (rng n) h with
    | Or.inl h1 => Nat.lt_trans (mem_rng_lt n j h1) (Nat.lt_succ_self n)
    | Or.inr h1 => by
      rw [h1]
      exact Nat.lt_succ_self n

theorem append_nil' {α : Type} : ∀ l : List α, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (append_nil' l)

variable {R : Type} (K : CRing R)

/-- the simplices of ∂Δ are the faces del Δ i, i < |Δ|. -/
theorem supp_bd (d : Nat) (Δ : List Nat) (e : List Nat × R) (he : e ∈ bdD K d Δ) :
    Exists fun i => i < d + 1 + 1 ∧ e.1 = del Δ i := by
  have he' : e ∈ faces K (d + 1) Δ K.one ++ [] := he
  have he2 : e ∈ faces K (d + 1) Δ K.one := by
    rw [append_nil'] at he'
    exact he'
  obtain ⟨i, hi, ei⟩ := mem_map_ex' _ e _ he2
  exact Exists.intro i (And.intro (mem_rng_lt _ i hi) (congrArg Prod.fst ei))

/-- a 0-cocycle on ∂Δ takes the value ψ(x) on every vertex of Δ. -/
theorem const0 (x : Nat) (t : List Nat) (hx : memB x t = false) (ht : 1 < t.length) (ψ : List Nat → R)
    (hψ : ∀ τ, Sub τ (x :: t) → τ.length = 0 + 1 + 1 → τ.length ≤ t.length → cob K (0 + 1) ψ τ = K.zero)
    (σ : List Nat) (hσ : Sub σ (x :: t)) (hl : σ.length = 1) : ψ σ = ψ [x] := by
  obtain ⟨v, ev⟩ := one_elt' σ hl
  rw [sphere_low K 0 x t hx ht ψ hψ σ hσ hl, ev]
  show K.add (K.mul K.one (cone K x ψ [])) K.zero = ψ [x]
  show K.add (K.mul K.one (ψ [x])) K.zero = ψ [x]
  lib_ring

/-- **cap with the fundamental cycle in the top degree**: ⟨ψ, ∂Δ ∩_d φ⟩ = ψ(x) ⟨φ, ∂Δ⟩ for 0-cocycles ψ. -/
theorem sphere_cap (x : Nat) (t : List Nat) (hx : memB x t = false) (d : Nat) (hd : t.length = d + 1) (hd1 : 1 < t.length)
    (φ ψ : List Nat → R)
    (hψ : ∀ τ, Sub τ (x :: t) → τ.length = 0 + 1 + 1 → τ.length ≤ t.length → cob K (0 + 1) ψ τ = K.zero) :
    ev K ψ (capc K d φ (bdD K d (x :: t))) = K.mul (ψ [x]) (ev K φ (bdD K d (x :: t))) := by
  rw [ev_cap, ← ev_mul]
  apply SphereHom.ev_ext_on K
  intro e he
  obtain ⟨i, hi, ei⟩ := supp_bd K d (x :: t) e he
  have hlen : e.1.length = d + 1 := by
    have h1 := len_del (x :: t) i (by
      show i < t.length + 1
      rw [hd]
      exact hi)
    rw [← ei] at h1
    exact Nat.succ.inj (h1.trans (congrArg Nat.succ hd))
  have hsub : Sub (e.1.drop d) (x :: t) := sub_drop (x :: t) d e.1 (by rw [ei]; exact sub_del (x :: t) i)
  show K.mul (φ (e.1.take (d + 1))) (ψ (e.1.drop d)) = K.mul (ψ [x]) (φ e.1)
  rw [take_all e.1 d hlen, const0 K x t hx hd1 ψ hψ (e.1.drop d) hsub (len_drop d e.1 hlen)]
  lib_ring

end SphereCap

#print axioms SphereCap.nil_false'
#print axioms SphereCap.mem_map_ex'
#print axioms SphereCap.one_elt'
#print axioms SphereCap.sub_cons
#print axioms SphereCap.sub_refl
#print axioms SphereCap.sub_del
#print axioms SphereCap.sub_tail
#print axioms SphereCap.sub_drop
#print axioms SphereCap.len_del
#print axioms SphereCap.len_drop
#print axioms SphereCap.take_all
#print axioms SphereCap.mem_app1
#print axioms SphereCap.mem_rng_lt
#print axioms SphereCap.append_nil'
#print axioms SphereCap.supp_bd
#print axioms SphereCap.const0
#print axioms SphereCap.sphere_cap
