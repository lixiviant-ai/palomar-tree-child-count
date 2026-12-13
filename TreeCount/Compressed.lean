module
public import TreeCount.Binary
@[expose] public section
namespace TreeChildCount
open Relation

theorem compressed_paths {α : Type*} {R : α → α → Prop} {K : α → Prop} {x y : α}
    (hx : K x) (hy : K y) :
    ReflTransGen (compressed R K) x y ↔ ReflTransGen R x y := by
  constructor
  · intro p
    clear hy
    induction p with
    | refl => exact .refl
    | tail _ e ih =>
      obtain ⟨_,hy2,w,hw,hp⟩ := e
      apply (ReflTransGen.tail ih hw).trans
      clear ih hw hy2
      induction hp with
      | refl => exact .refl
      | tail _ h h' => exact .tail h' h.2
  · intro p
    have aux : ∀ z, ReflTransGen R x z → ∃ a, K a ∧ ReflTransGen (compressed R K) x a ∧
        (z = a ∨ ∃ w, R a w ∧ ReflTransGen (fun u v => ¬ K u ∧ R u v) w z) := by
      intro z hz
      induction hz with
      | refl => exact ⟨x,hx,.refl,.inl rfl⟩
      | @tail u v _ e ih =>
        obtain ⟨a,ha,pa,h⟩ := ih
        rcases h with rfl | ⟨w,hw,pw⟩
        · exact ⟨_,ha,pa,.inr ⟨_,e,.refl⟩⟩
        by_cases hu : K u
        · exact ⟨u,hu,.tail pa ⟨ha,hu,w,hw,pw⟩,.inr ⟨_,e,.refl⟩⟩
        · exact ⟨a,ha,pa,.inr ⟨w,hw,.tail pw ⟨hu,e⟩⟩⟩
    obtain ⟨a,ha,pa,h⟩ := aux y p
    rcases h with rfl | hw
    · exact pa
    · exact .tail pa ⟨ha,hy,hw⟩

end TreeChildCount
