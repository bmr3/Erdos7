# Erdős 7 · Correspondencia de las tablas y los máximos

Se considera una familia finita de congruencias con módulos impares mayores que uno, distintos dos a dos, que cubre los enteros. El objetivo es que el mínimo común múltiplo de los módulos tenga al menos diez divisores primos distintos. Esta revisión contiene pruebas parciales en Lean 4.28.0. La [revisión matemática 24](Erdos7_Revision24.pdf) sigue dependiendo de una comprobación externa.

## Cobertura y transporte

Las listas de planes de Plan18 y Restricted19 tienen 207 y 6 grupos, respectivamente. Hay 27 tarifas del primer tipo y 12 del segundo. Las listas se extraen de los originales y se verifica por igualdad de listas que las 11.322 cabeceras corresponden a ambas ramas de las 5.661 parejas. La prueba de cobertura es `allPlans` en [Exhaustive25](../Lean/Exhaustive25.lean). La procedencia textual de las definiciones extraídas se comprueba en el guion de generación.

Cada sustitución tiene un vértice de partida, una dirección de la tabla común y un testigo de permutación. [PermCert25](../Lean/PermCert25.lean) verifica las inversas sobre cinco filas, cuatro columnas y siete bloques. También comprueba las ramas de las filas, el dominio activo, la incidencia de los bloques y la masa de las veinte celdas. Se admite la identidad si los dos índices coinciden. [OrbitRoutes25](../Lean/OrbitRoutes25.lean) comprueba que los índices cubiertos por los testigos reconstruyen la máscara y que el presupuesto testigo no excede el original.

En la exportación hay 3.999 sustituciones antes de duplicar las ramas, 2.808 identidades y 1.191 con desplazamiento. El último conjunto usa 223 cuádruplas distintas de grupo, partida, destino y permutación. El recuento procede del generador. La conclusión en Lean cuantifica sobre **todo dígito enmascarado**. La misma transformación lleva el vértice, la marca y las celdas durante toda la suma, antes de maximizar. Se verifican tanto el máximo independiente como el de marca común para cualquier curva. Véanse [la demostración de transporte](Transport25.md) y [el paso a los pagos](../Lean/Pay25.lean).

## Correspondencia geométrica

Para la suma independiente, la palabra 0 es la esquina y las palabras 1 a 11 representan las once columnas restantes con profundidad vertical cero. La palabra 12 agrupa las 96 capas de profundidad positiva. Para la suma común las cuatro palabras son esquina, fila, columna e interior. [Boundary25](../Lean/Boundary25.lean) preserva el redondeo por capa. [PartOrigins25](../Lean/PartOrigins25.lean) descompone el importe empaquetado en ese mismo orden y demuestra cómo pasar de las desigualdades locales al total. La expresión de 32 clases figura en [Grupo24](../group/Grupo24.md).

En [Local25](../Lean/Local25.lean) se evalúan las 39 tarifas juntas en campos de 128 bits. Sean S la suma de pagos antes de concentrar la carga, D la cota propuesta y A y B los pagos de una celda antes y después de concentrar en ella. Para cada candidato se exige

$$
S\le D,\qquad B\le A+(D-S)
$$

en cada campo. [LocalProof25](../Lean/LocalProof25.lean) justifica la lectura de los campos y el control de los acarreos. [LocalMax25](../Lean/LocalMax25.lean) obtiene la cota para todas las celdas y las 140 posiciones interiores. Se comprueba la igualdad del techo resultante con la palabra del lote original en [LocalLink25](../Lean/LocalLink25.lean).

La instancia de [WindowChecked25](../Lean/WindowChecked25.lean) comprende el grupo 0 y los vértices 0, 1, 2, 28, 29 y 30. Incluye las 39 tarifas, las dos ramas y las doce capas, un total de 5.616 cotas. Para todo cuádruplo fijo se deduce también una cota de la suma de esas doce capas mediante la rama correspondiente. Los seis vértices están fuera de la máscara. Esta consecuencia no verifica las cuatro palabras de las entradas de la tabla común. En [WindowParts25](../Lean/WindowParts25.lean), `only_positive` deja únicamente la palabra 12 para estas posiciones concretas.

## Las tres familias posteriores

| Familia | Columnas originales | Pares con vértice | Resultado aritmético |
|---|---:|---:|---|
| Intermedia | 209 | 29.260 | `actualMiddle` |
| Ordinaria | 1.900 | 266.000 | `actualMain` |
| Secundaria | 1.502 | 210.280 | `actualLeaf` |

En [Totals25](Totals25.md) se detalla el control de 2.216 registros y 3.611 columnas de origen. El kernel comprueba el coste de cada coordenada utilizando los 41 componentes propuestos, el máximo alto y, si interviene, el cargo de la marca elegida. La prueba de esta suma no depende de la corrección del generador C++. Para usarla con las funciones geométricas se necesitan las cotas de sus componentes.

[Dos comparaciones directas](../direct/README.md) incluyen las 108 capas de la tarifa baja. La clave intermedia 73107 usa el vértice 22 y la ordinaria 143829 el vértice 39. Sus cotas bajas respectivas son 3.042.923.110 y 1.989.939.193. Los demás componentes de esos dos costes se mantienen como importes suministrados. La verificación de la identificación de los pesos con el generador histórico sigue pendiente.

[LaterGeo25](../Lean/LaterGeo25.lean) identifica el máximo sobre los 280 índices con el supremo sobre las marcas de la cuadrícula mediante `worst_rates`. Cada término es el mínimo de los dos mayorantes. En el refinado se mantiene la celda distinguida durante toda la suma. Las 39 tarifas pueden alcanzar su máximo en marcas distintas. La tarifa baja se evalúa en la marca extraída de la clave y la cola se toma constante. La alta se evalúa en su máximo y, en la familia secundaria, en la marca seleccionada para el descuento. Los teoremas `middle`, [`ordinary`](../Lean/LaterChecked25.lean) y `secondary` dan la comparación con el campo de coste de la tabla original bajo `localFits` y la condición de descuento cuando procede.

Para las dos claves indicadas, [DirectRates25](../direct/DirectRates25.lean) usa la misma definición de máximo que LaterGeo25 y demuestra `main_low` y `mid_low`. Las proposiciones `main_remaining` y `mid_remaining` ya no exigen la desigualdad de la tarifa baja. Sus hipótesis identifican la función baja con la de la instancia y acotan las otras 39 tarifas, la cola y la tarifa alta.

## Frontera de la prueba

- El teorema [`allOrbitBills`](../Lean/Finish25.lean) verifica el transporte para las tablas concretas y las 280 desigualdades monetarias de cada sustitución. Es incondicional.
- [`initial_components`](../Lean/InitialParts25.lean) requiere `LocalPieces IndependentData CommonData`. Por cada dígito sin máscara hay que acotar las doce capas del borde y el subtotal de profundidad positiva. Para cada entrada común se necesitan las cuatro cotas por marca. El universo anterior a reducciones por simetría contiene 1.577.082 posiciones independientes con rama y 786.240 posiciones comunes con marca. Son tamaños de dominio. La cuenta independiente es 11.322 por 140 menos dos veces 3.999.
- [`paid_normalized`](../Lean/InitialParts25.lean) añade la condición de que cada vértice se normalice mediante una acción admisible. Permite tomar el menor presupuesto de la fibra, aunque los presupuestos difieran. Falta instanciar el normalizador histórico y enlazar todos los precios con los perfiles reales en la cadena de cierre.
- En las tres familias posteriores queda por verificar para todos los datos la construcción de las tarifas y sus cotas individuales, incluida la condición de la marca alta seleccionada. Los resultados aritméticos por sí solos no dan `Later21`.
- La compilación de esta revisión usa definiciones extraídas del proyecto para aislar la parte finita. Falta unir las conclusiones con `Initial23` y `Later21` en el entorno completo de [Closure23](../Lean/Closure23.lean). En particular, no se ha obtenido una demostración incondicional del enunciado de diez primos en Lean.

## Reproducción

Desde la raíz del repositorio en Linux de 64 bits con Bash, GNU coreutils, tar, xz, Python 3.10 o posterior, NumPy, Lean 4.28.0 y Mathlib para esa versión. `LEAN_PATH` debe incluir las rutas absolutas de Mathlib y de sus dependencias. Si se usa Lake, se puede ejecutar desde el entorno del proyecto de Mathlib con una ruta absoluta al guion. Conviene usar un solo proceso en máquinas con poca memoria.

~~~bash
sha256sum -c --quiet SHA256SUMS
GENERATE_ONLY=1 bash checks/reproduce25.sh
JOBS=2 bash checks/reproduce25.sh
~~~

El primer modo regenera y contrasta fuentes y certificados. El segundo compila también la parte inicial, las tres familias y las dos comparaciones directas. La comprobación normal usa las propuestas empaquetadas en tres fragmentos de archivo xz. Para generarlas de nuevo a partir de los pesos se añade `REGENERATE25=1`, con un compilador C++17. Para una repetición adicional de los lotes principales se puede añadir `REPLAY=1`. Los guiones [initial25.sh](../checks/initial25.sh) y [verify_totals25.sh](../exact/verify_totals25.sh) también permiten verificar cada etapa por separado. La [comprobación externa de la revisión 24](../verify24.sh) permanece disponible.

La ejecución documentada se hizo por etapas. Algunas se reanudaron por presión de memoria. Se compararon los archivos regenerados con los usados para compilar y se comprobaron de nuevo módulos concretos con `leanchecker`. No se repitió desde cero la compilación completa en una sola invocación del guion unificado. Los registros de [la etapa inicial](../logs/Initial25.log), [los máximos](../logs/axioms25.log), [las tres familias](../logs/Totals25.log), [los ejemplos](../direct/checked.log) y [la repetición de módulos](../logs/ReplayParts25.log) distinguen las comprobaciones realizadas. Los teoremas finales auditados usan como máximo `propext`, `Classical.choice` y `Quot.sound`.
