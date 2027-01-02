# Revisión 27 de la cota de diez primos

El enunciado de interés es que toda cobertura finita de los enteros por clases de congruencia de módulos impares distintos mayores que uno tiene al menos diez divisores primos distintos en el mínimo común múltiplo de los módulos. Esta revisión demuestra la parte inicial y varias familias de cotas posteriores. La conclusión sobre el número de primos sigue condicionada.

## Resultado inicial

En el entorno aislado, `Stage27.initial : OddCoverClosure23.Initial23` no tiene hipótesis. La demostración utiliza las definiciones históricas reconstruidas por [historical27.py](../exact/historical27.py). La [tabla de huellas](../certificates/Original27.sha256) identifica los archivos utilizados y [la nota de integración](Integracion27.md) precisa qué se recompiló.

| Componente | Resultado en Lean |
| --- | --- |
| 208 grupos adicionales y grupo 0 de la revisión 26 | `Exact27.paid : CommonCorner26.Splits IndependentData` |
| 15.275 posiciones de `newJobs` | `FastMark27.all_paid : CommonCorner26.Fewer` |
| Acoplamiento y orígenes de las entradas | `Exact27.initialBills`, `Exact27.origins` |
| Columnas para el presupuesto histórico concreto | `History27.columnsTransfer` |
| Resultado combinado | `Stage27.initial` |

Los 26 lotes de ocho grupos contienen propuestas de cotas. Para cada grupo se recomputan los valores antes y después de aplicar un incremento a una celda activa. Para una posición fija, sean $s$ la suma de los valores iniciales, $b_z$ y $a_z$ los valores ponderados antes y después del incremento, y $D$ la cota propuesta. Basta verificar $s\le D$ y $a_z\le b_z+(D-s)$ para toda celda. Se comprueban los límites de cada campo de 128 bits antes de extraer desigualdades por componente. Los módulos [Prices27](../independent27/Prices27.lean), [Geometry27](../independent27/Geometry27.lean) y [Candidate27](../independent27/Candidate27.lean) justifican esta interpretación de los paquetes.

Se utilizan las 140 posiciones en el origen, las 28 proyecciones de columna y bloque en el borde horizontal, las cinco filas en el vertical y una posición interior cuando ambos factores han perdido la dependencia espacial. El nivel horizontal uno se separa de los niveles dos a once. Se conservan las dos ramas y las 39 tarifas. Las cuatro verificaciones de lectura comparan los resultados con los importes de las entradas originales. `covered` prueba que todo grupo de la tabla que no sea cero está en algún lote. El acceso a certificados binarios aporta literales de números naturales, sin axiomas sobre su significado.

Para las marcas comunes se usan las esquinas verificadas en la revisión 26. Sobre las otras 107 capas se calcula para cada posición la suma de partida más el máximo incremento. Las ocho combinaciones de restricciones sobre fila, columna y bloque se evalúan con la misma marca de referencia. [MarkDue27](../independent27/MarkDue27.lean) demuestra que este cálculo domina `secondPart`. Tres cortes de 3.820 elementos y un sufijo sin truncar cubren la lista entera, como demuestra [CommonPaid27](../independent27/CommonPaid27.lean). El directorio [common27](../common27/) ofrece una reducción opcional que solo usa el kernel. Sus cifras de trabajo pendiente corresponden a esa vía alternativa.

## Corrección de las tarifas secundarias

En la generación histórica, la rutina de refinamiento puede detenerse una vez que la factura cabe en el presupuesto. Si se detiene antes de examinar la marca alta, la posición de la tabla auxiliar puede conservar su cero inicial. El valor almacenado no justifica una cota geométrica de cero. La revisión preserva los archivos históricos para que sigan siendo reproducibles.

Escribimos $A$ para la suma de las partidas distintas de la tarifa alta, $H$ para su máximo presupuestado, $S$ para la tarifa de una marca visible y $L$ para el límite. El teorema [Repair27.leaf](../Lean/Repair27.lean) utiliza la siguiente dicotomía.

* Si $A+H\le L$, incluso el coste máximo está cubierto.
* Si $A+H>L$ y la marca es visible, se exige $7A+H+6S\le7L$. El cálculo usa la tarifa de la geometría, con la marca determinada por la clave o por el índice de columna.

En [Count27](../independent27/Count27.lean), Lean cuenta 55.476 campos visibles con cero y verifica que todos satisfacen la primera desigualdad. En 21.768 posiciones visibles es necesaria la segunda. [High27.paid](../independent27/Discount27.lean) la demuestra sin asumir las demás tarifas. La comprobación intenta primero la cota gruesa. Si hace falta, fija una celda distinguida, maximiza sobre las 140 posiciones por capa, suma las 108 capas con redondeo superior y toma el máximo sobre la celda distinguida al final. [HighRefined27](../independent27/HighRefined27.lean) demuestra la validez del procedimiento. La ruta final prescinde de la premisa antigua `Gaps`.

## Tarifas bajas

[LowPaid27](../Lean/LowPaid27.lean) verifica la tarifa baja de las 209 filas intermedias y de las 107 secundarias en los 140 vértices de cada una. Las 44.240 cotas usan los pesos individuales de las celdas y la marca de la fila. El cálculo toma el mínimo válido entre la cota de marca común y la cota refinada. [LowCoverage27](../independent27/LowCoverage27.lean) prueba las longitudes de las listas y la cobertura por intervalos de índices, incluido el último intervalo incompleto.

## Qué queda para el rango

[Zipped27](../Lean/Zipped27.lean) extrae las facturas de las pruebas espaciales. Las transposiciones verificadas evitan 8.260 vértices intermedios, 12.012 principales y 896 secundarios. Para la tarifa de código 134 se certifican las 209 filas intermedias y las 185 principales de pesos uniformes. Son 55.160 máximos con 280 marcas cada uno. Las cifras se solapan con las reducciones por simetría.

[SpatialProof27](../independent27/SpatialProof27.lean) justifica el cálculo sobre una curva de precios cualquiera. [SpatialTests27](../Lean/SpatialTests27.lean) conecta las listas de curvas y palabras con el predicado de cobertura de tarifas. Las filas principales y secundarias están alineadas con los datos de origen por [SpatialRows27](../Lean/SpatialRows27.lean). Un registro de axiomas debe leerse junto con la firma del teorema. Una proposición que aparece como argumento sigue pendiente, aunque no haya axiomas adicionales.

[Last27](../Lean/Last27.lean) concreta las tres premisas de `OpenSpatial` mediante verificadores booleanos. La implicación está demostrada. No se ha certificado un resultado verdadero para las tres evaluaciones completas.

| Verificador | Trabajo pendiente sobre los vértices que conserva la simetría |
| --- | --- |
| `Spatial27.Mid` | Tarifa alta y las otras 38 de continuación en las 209 filas intermedias. |
| `Spatial27.Main` | Tarifas baja y alta en las 1.900 principales. Faltan 38 de continuación en las 185 uniformes y 39 en las otras 1.715. |
| `Spatial27.Leaf` | Máximo de la tarifa alta y 39 de continuación en las 107 secundarias. Ya están probadas las comparaciones individuales que permiten el descuento. |

* La ruta de la revisión 23 necesita las tres familias espaciales, el margen de [MiddleGap27](../Lean/MiddleGap27.lean) y la aplicación del teorema histórico `rank_ten23`.
* La ruta de las facturas directas pasa por `Stage27.later20`. Evita el margen de la revisión 21 y requiere los teoremas históricos de conversión inicial y rango 20.

Las [plantillas del árbol histórico](ArbolNativo27.md) indican cómo aplicar esos teoremas. La extracción aislada reutiliza nombres de declaraciones. Una compilación conjunta requiere reconstruir los importes y pruebas sobre un único conjunto de definiciones. Las plantillas no constituyen esa compilación.

## Reproducción y confianza

Usar Linux, Bash, Python 3 con NumPy, Lean y leanc 4.28.0, y Mathlib compilada con rutas absolutas en `LEAN_PATH`. Se mantienen las dependencias de las verificaciones anteriores. Desde la raíz del repositorio, la primera orden regenera los datos y comprueba las huellas. La segunda añade la compilación. La variable `JOBS` controla el paralelismo.

~~~bash
GENERATE_ONLY=1 COMMON_KERNEL27=1 bash checks/reproduce27.sh
JOBS=3 REPLAY=1 bash checks/reproduce27.sh
~~~

Los cálculos masivos emplean `native_decide`. Los módulos de cálculo puro se traducen a C con Lean y se compilan con `leanc` en el directorio temporal. Se cargan únicamente las bibliotecas generadas para esa ejecución. La base de confianza incluye `Lean.ofReduceBool` y `Lean.trustCompiler` junto con `propext`, `Classical.choice` y `Quot.sound`. La repetición de los módulos de enlace con `leanchecker` conserva las dependencias nativas de los módulos importados. Los resultados no equivalen a una comprobación completa solo con el kernel.

La validación de esta revisión utilizó los objetos ya construidos de las revisiones anteriores. Se regeneraron las entradas disponibles y se compilaron los módulos nuevos por etapas. Falta una compilación completa desde una copia limpia de todo el repositorio.
