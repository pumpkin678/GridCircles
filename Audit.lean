import A384700
open GridCircles
#check GridCircles.a384700_geometric
#check GridCircles.a384700_even
#check GridCircles.a384700_odd
#check GridCircles.unique_circle
example : count 1 = 0 := by have h := a384700 1; norm_num at h; omega
example : count 2 = 1 := by have h := a384700 2; norm_num at h; omega
example : count 5 = 52 := by have h := a384700 5; norm_num at h; omega
example : (throughThree 50).ncard = 61825 := by
  have h := (a384700_geometric 50).2
  norm_num at h
  omega
