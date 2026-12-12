if LoadPackage("primgrp")<>true then Error("PrimGrp is required"); fi;
if IsExistingFile("pq_transitive_groups/gap/product_action.g") then
  PQRepositoryDirectory := Directory(Filename(DirectoryCurrent(), "pq_transitive_groups"));;
  Read("pq_transitive_groups/gap/product_action.g");;
  Read("pq_transitive_groups/gap/affine.g");;
  Read("pq_transitive_groups/gap/simple.g");;
  Read("pq_transitive_groups/gap/affine_conjugacy.g");;
  Read("pq_transitive_groups/gap/conjugacy.g");;
  Read("pq_transitive_groups/gap/constructor.g");;
else
  PQRepositoryDirectory := DirectoryCurrent();;
  Read("gap/product_action.g");;
  Read("gap/affine.g");;
  Read("gap/simple.g");;
  Read("gap/affine_conjugacy.g");;
  Read("gap/conjugacy.g");;
  Read("gap/constructor.g");;
fi;
