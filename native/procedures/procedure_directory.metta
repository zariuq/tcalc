; Prepare relative clause and step spans from an admitted procedure table.

!(import! &self "procedure_compile.metta")

(= (pc:pack-rows $start $blocks)
   (if (== $blocks ()) (PackedRows () ())
       (let* ((($head $tail) (decons-atom $blocks))
              ($count (size-atom $head))
              ((PackedRows $rows $data) (pc:pack-rows (+ $start $count) $tail)))
         (PackedRows (cons-atom ($start $count) $rows) (pc:append $head $data)))))

(= (pc:program-directory None) None)
(= (pc:program-directory (Some $program))
   (let* (((PackedRows $procedures $clauses) (pc:pack-rows 0 $program))
          ((PackedRows $spans $steps) (pc:pack-rows 0 $clauses)))
     (Some ($procedures $spans $steps))))
