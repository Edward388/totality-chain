/-
  ym/TorusSites — T45C-g1 step 42 (periodic box geometry, part 3): the site list of stmt/clay/WilsonG is the box,
  without repetitions.
    mem_range        x ∈ List.range n ⇒ x < n;   nodup_range   List.range n has no repetitions
    foldr_blk        foldr (fun x acc => f x ++ acc) acc₀ l = catL (l.map f) ++ acc₀ (pointwise form)
    nodup_cat_key    blocks f x tagged by x (k e = x on f x), l duplicate-free, each block duplicate-free ⇒
                     catL (l.map f) duplicate-free
    sites_eq         sites H = catL over a, b, c of the blocks (coords H).map ⟨a, b, c, ·⟩
    mem_coords       a ∈ coords H ⇒ InB H a;   nodup_coords
    mem_sites        z ∈ sites H ⇒ InBoxB H z;   nodup_sites
  Lean 4 core only, no axioms.
-/
import ym.TorusSh
import ym.InjCount

namespace TorusSites

open YMChain hiding Site sites up
open InjCount Open.YangMills Open.YangMillsC TorusIdx TorusSh

/-! ## decidable equality of directions and sites (built by hand, no derived code) -/

instance decDir : DecidableEq Dir := fun a b =>
  if h : a.idx = b.idx then isTrue (idx_inj a b h) else isFalse (fun e => h (congrArg Dir.idx e))

instance decSite : DecidableEq Site := fun a b =>
  if h0 : a.c0 = b.c0 then
    if h1 : a.c1 = b.c1 then
      if h2 : a.c2 = b.c2 then
        if h3 : a.c3 = b.c3 then isTrue (site_ext a b h0 h1 h2 h3)
        else isFalse (fun e => h3 (congrArg Open.YangMills.Site.c3 e))
      else isFalse (fun e => h2 (congrArg Open.YangMills.Site.c2 e))
    else isFalse (fun e => h1 (congrArg Open.YangMills.Site.c1 e))
  else isFalse (fun e => h0 (congrArg Open.YangMills.Site.c0 e))

/-! ## ranges -/

theorem mem_loop : ∀ (n : Nat) (acc : List Nat) (x : Nat), memL x (List.range.loop n acc) → x < n ∨ memL x acc
  | 0, _, _, h => Or.inr h
  | n + 1, acc, x, h => by
    rcases mem_loop n (n :: acc) x h with h1 | h1 | h1
    · exact Or.inl (Nat.lt_succ_of_lt h1)
    · rw [h1]; exact Or.inl (Nat.lt_succ_self n)
    · exact Or.inr h1

theorem mem_range (n x : Nat) (h : memL x (List.range n)) : x < n :=
  (mem_loop n [] x h).elim id False.elim

theorem nodup_loop : ∀ (n : Nat) (acc : List Nat), nodupL acc → (∀ y, memL y acc → n ≤ y) →
    nodupL (List.range.loop n acc)
  | 0, _, h, _ => h
  | n + 1, acc, h, hb => nodup_loop n (n :: acc)
      ⟨fun hm => Nat.not_succ_le_self n (hb n hm), h⟩
      (fun y hy => hy.elim (fun e => by rw [e]; exact Nat.le_refl n) (fun hy => Nat.le_of_succ_le (hb y hy)))

theorem nodup_range (n : Nat) : nodupL (List.range n) := nodup_loop n [] trivial (fun _ h => False.elim h)

/-! ## concatenated blocks -/

def catL {A : Type} : List (List A) → List A
  | [] => []
  | b :: bs => b ++ catL bs

theorem app_assoc' {A : Type} : ∀ l m k : List A, (l ++ m) ++ k = l ++ (m ++ k)
  | [], _, _ => rfl
  | a :: l, m, k => congrArg (fun t => a :: t) (app_assoc' l m k)

theorem app_nil'' {A : Type} : ∀ l : List A, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (fun t => a :: t) (app_nil'' l)

theorem foldr_blk {A B : Type} (g : A → List B → List B) (f : A → List B) (hg : ∀ x acc, g x acc = f x ++ acc)
    (acc0 : List B) : ∀ l : List A, l.foldr g acc0 = catL (l.map f) ++ acc0
  | [] => rfl
  | x :: l => by
    show g x (l.foldr g acc0) = (f x ++ catL (l.map f)) ++ acc0
    rw [hg, foldr_blk g f hg acc0 l, app_assoc']

theorem mem_app {A : Type} (a : A) : ∀ l m : List A, memL a (l ++ m) → memL a l ∨ memL a m
  | [], _, h => Or.inr h
  | _ :: l, m, h => h.elim (fun e => Or.inl (Or.inl e)) (fun h => (mem_app a l m h).elim (fun h => Or.inl (Or.inr h)) Or.inr)

theorem nodup_app {A : Type} : ∀ l m : List A, nodupL l → nodupL m → (∀ a, memL a l → ¬ memL a m) → nodupL (l ++ m)
  | [], _, _, hm, _ => hm
  | a :: l, m, hl, hm, hd => ⟨fun h => (mem_app a l m h).elim hl.1 (hd a (Or.inl rfl)),
      nodup_app l m hl.2 hm (fun b hb => hd b (Or.inr hb))⟩

theorem mem_cat {A B : Type} (f : A → List B) (e : B) : ∀ l : List A, memL e (catL (l.map f)) → ∃ x, memL x l ∧ memL e (f x)
  | [], h => False.elim h
  | x :: l, h => (mem_app e (f x) _ h).elim (fun h => ⟨x, Or.inl rfl, h⟩)
      (fun h => let ⟨y, hy, he⟩ := mem_cat f e l h; ⟨y, Or.inr hy, he⟩)

theorem nodup_cat_key {A B : Type} (f : A → List B) (k : B → A) (hk : ∀ x e, memL e (f x) → k e = x) :
    ∀ l : List A, nodupL l → (∀ x, memL x l → nodupL (f x)) → nodupL (catL (l.map f))
  | [], _, _ => trivial
  | x :: l, hl, hf => nodup_app (f x) _ (hf x (Or.inl rfl)) (nodup_cat_key f k hk l hl.2 (fun y hy => hf y (Or.inr hy)))
      (fun e he he' => by
        obtain ⟨y, hy, hey⟩ := mem_cat f e l he'
        have e1 := hk x e he
        have e2 := hk y e hey
        rw [e1] at e2
        rw [e2] at hl
        exact hl.1 hy)

theorem mem_map' {A B : Type} (f : A → B) (b : B) : ∀ l : List A, memL b (l.map f) → ∃ a, memL a l ∧ b = f a
  | [], h => False.elim h
  | a :: l, h => h.elim (fun e => ⟨a, Or.inl rfl, e⟩) (fun h => let ⟨c, hc, e⟩ := mem_map' f b l h; ⟨c, Or.inr hc, e⟩)

theorem nodup_map_inj {A B : Type} (f : A → B) (hf : ∀ a a', f a = f a' → a = a') :
    ∀ l : List A, nodupL l → nodupL (l.map f)
  | [], _ => trivial
  | a :: l, hl => ⟨fun h => by
      obtain ⟨c, hc, e⟩ := mem_map' f (f a) l h
      rw [hf a c e] at hl
      exact hl.1 hc, nodup_map_inj f hf l hl.2⟩

theorem cat_single {A B : Type} (g : A → B) : ∀ l : List A, catL (l.map (fun x => [g x])) = l.map g
  | [] => rfl
  | x :: l => by
    show g x :: catL (l.map (fun x => [g x])) = g x :: l.map g
    rw [cat_single g l]

/-! ## the box -/

theorem mem_coords (H : Nat) (a : Int) (h : memL a (coords H)) : InB H a := by
  obtain ⟨i, hi, e⟩ := mem_map' _ a _ h
  refine ⟨i, mem_range _ i hi, ?_⟩
  rw [e]; lib_int

theorem coord_inj (H : Nat) (i j : Nat) (e : Int.ofNat i - Int.ofNat H = Int.ofNat j - Int.ofNat H) : i = j := by
  have e2 : Int.ofNat i = Int.ofNat j :=
    calc Int.ofNat i = (Int.ofNat i - Int.ofNat H) + Int.ofNat H := by lib_int
      _ = (Int.ofNat j - Int.ofNat H) + Int.ofNat H := by rw [e]
      _ = Int.ofNat j := by lib_int
  exact Int.ofNat.inj e2

theorem nodup_coords (H : Nat) : nodupL (coords H) :=
  nodup_map_inj _ (fun i j e => coord_inj H i j e) _ (nodup_range _)

/-- the blocks of the site list -/
def blk3 (H : Nat) (a b c : Int) : List Site := (coords H).map (fun d => ⟨a, b, c, d⟩)
def blk2 (H : Nat) (a b : Int) : List Site := catL ((coords H).map (blk3 H a b))
def blk1 (H : Nat) (a : Int) : List Site := catL ((coords H).map (blk2 H a))

theorem l3 (H : Nat) (a b c : Int) (acc : List Site) :
    (coords H).foldr (fun d acc => (⟨a, b, c, d⟩ : Site) :: acc) acc = blk3 H a b c ++ acc :=
  (foldr_blk (fun d acc => (⟨a, b, c, d⟩ : Site) :: acc) (fun d => [(⟨a, b, c, d⟩ : Site)]) (fun _ _ => rfl) acc
    (coords H)).trans (congrArg (fun t => t ++ acc) (cat_single (fun d => (⟨a, b, c, d⟩ : Site)) (coords H)))

theorem l2 (H : Nat) (a b : Int) (acc : List Site) :
    (coords H).foldr (fun c acc => (coords H).foldr (fun d acc => (⟨a, b, c, d⟩ : Site) :: acc) acc) acc
      = blk2 H a b ++ acc :=
  foldr_blk _ (blk3 H a b) (fun c acc => l3 H a b c acc) acc _

theorem l1 (H : Nat) (a : Int) (acc : List Site) :
    (coords H).foldr (fun b acc => (coords H).foldr (fun c acc =>
      (coords H).foldr (fun d acc => (⟨a, b, c, d⟩ : Site) :: acc) acc) acc) acc = blk1 H a ++ acc :=
  foldr_blk _ (blk2 H a) (fun b acc => l2 H a b acc) acc _

theorem sites_eq (H : Nat) : sites H = catL ((coords H).map (blk1 H)) :=
  (foldr_blk _ (blk1 H) (fun a acc => l1 H a acc) [] (coords H)).trans (app_nil'' _)

theorem mem_blk3 (H : Nat) (a b c : Int) (z : Site) (h : memL z (blk3 H a b c)) :
    z.c0 = a ∧ z.c1 = b ∧ z.c2 = c ∧ InB H z.c3 := by
  obtain ⟨d, hd, e⟩ := mem_map' _ z _ h
  rw [e]; exact ⟨rfl, rfl, rfl, mem_coords H d hd⟩

theorem mem_blk2 (H : Nat) (a b : Int) (z : Site) (h : memL z (blk2 H a b)) :
    z.c0 = a ∧ z.c1 = b ∧ InB H z.c2 ∧ InB H z.c3 := by
  obtain ⟨c, hc, hz⟩ := mem_cat _ z _ h
  have m := mem_blk3 H a b c z hz
  refine ⟨m.1, m.2.1, ?_, m.2.2.2⟩
  rw [m.2.2.1]; exact mem_coords H c hc

theorem mem_blk1 (H : Nat) (a : Int) (z : Site) (h : memL z (blk1 H a)) :
    z.c0 = a ∧ InB H z.c1 ∧ InB H z.c2 ∧ InB H z.c3 := by
  obtain ⟨b, hb, hz⟩ := mem_cat _ z _ h
  have m := mem_blk2 H a b z hz
  refine ⟨m.1, ?_, m.2.2.1, m.2.2.2⟩
  rw [m.2.1]; exact mem_coords H b hb

/-- **every listed site lies in the box** -/
theorem mem_sites (H : Nat) (z : Site) (h : memL z (sites H)) : InBoxB H z := by
  rw [sites_eq] at h
  obtain ⟨a, ha, hz⟩ := mem_cat _ z _ h
  have m := mem_blk1 H a z hz
  refine ⟨?_, m.2.1, m.2.2.1, m.2.2.2⟩
  rw [m.1]; exact mem_coords H a ha

theorem mk_inj (a b c d d' : Int) (e : (⟨a, b, c, d⟩ : Site) = ⟨a, b, c, d'⟩) : d = d' := congrArg Open.YangMills.Site.c3 e

/-- **the site list has no repetitions** -/
theorem nodup_sites (H : Nat) : nodupL (sites H) := by
  rw [sites_eq]
  refine nodup_cat_key (blk1 H) Open.YangMills.Site.c0 (fun a z hz => (mem_blk1 H a z hz).1) _ (nodup_coords H) (fun a _ => ?_)
  refine nodup_cat_key (blk2 H a) Open.YangMills.Site.c1 (fun b z hz => (mem_blk2 H a b z hz).2.1) _ (nodup_coords H) (fun b _ => ?_)
  refine nodup_cat_key (blk3 H a b) Open.YangMills.Site.c2 (fun c z hz => (mem_blk3 H a b c z hz).2.2.1) _ (nodup_coords H) (fun c _ => ?_)
  exact nodup_map_inj _ (fun d d' e => mk_inj a b c d d' e) _ (nodup_coords H)

end TorusSites

#print axioms TorusSites.mem_range
#print axioms TorusSites.nodup_range
#print axioms TorusSites.foldr_blk
#print axioms TorusSites.nodup_cat_key
#print axioms TorusSites.sites_eq
#print axioms TorusSites.mem_coords
#print axioms TorusSites.nodup_coords
#print axioms TorusSites.mem_sites
#print axioms TorusSites.nodup_sites
