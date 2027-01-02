# Candidatos de marca fija y 15.275 comparaciones restantes

Esta etapa usa los datos y las definiciones de `common26`. En una capa con profundidad horizontal positiva u y profundidad vertical cero, llamemos A al coste sin redondear en la posición de la marca. El máximo que permite mover la fila se acota mediante el coste independiente redondeado H, multiplicado por el denominador de capa d. El numerador de la carga común queda acotado por A + u·d·H. El denominador común es (u+1)·d. La prueba `CommonCorner26.rebate` establece la desigualdad con su redondeo exacto.

El generador busca cien combinaciones frecuentes de grupo, columna, bloque y marca. Para cada una propone cotas para el candidato fijo A en las once capas y las 39 tarifas. En las capas horizontales positivas la fila objetivo no afecta a este candidato. El kernel comprueba las cotas, la correspondencia de los índices y la comparación final con el presupuesto testigo. Si el índice no tiene un certificado válido o el presupuesto es insuficiente, la marca se conserva.

`CommonCorner26.newCount` da el tamaño de la lista final `newJobs`. Son **15.275** comparaciones, 1.094 menos que en el recuento anterior. Bajo las cotas geométricas independientes, se descartan 770.965 de las 786.240 comparaciones comunes, el 98,06 %. El resultado no cambia la hipótesis sobre las cotas independientes. En `Fewer26.lean`, `CommonCorner26.initial_fewer` deduce `InitialBills` a partir de `Splits IndependentData` y `Fewer`. Esta segunda premisa requiere `Due` para cada elemento de la lista final. Ambas premisas quedan abiertas en esta etapa.

## Reproducción

Use los directorios de objetos compilados de las etapas anteriores, con Mathlib en rutas absolutas de LEAN_PATH, Lean 4.28.0 y Python con NumPy. El tercer directorio es opcional, debe estar vacío y conserva los módulos generados. La comprobación del recuento puede requerir varios GiB de memoria.

~~~bash
GENERATE_ONLY=1 bash few26/reproduce_few26.sh
bash few26/reproduce_few26.sh "$initial" "$out_common" "$out_few"
~~~

La primera orden comprueba los hashes de las dos fuentes generadas sin compilar Lean. `REPLAY=1` vuelve a comprobar el último módulo con leanchecker.
